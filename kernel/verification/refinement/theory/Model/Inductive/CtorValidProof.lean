module

public import Model.Inductive.CtorValid
public import Model.Inductive.RecRows

/-!
# Container constructor validity proofs (`Model.Inductive.CtorValidProof`, N4 and N5′)

Completes `ctor-valid.md` §§2–4 on top of `Model.Inductive.CtorValid`:
- §2: `aux_ord_spec_setup`, joint induction `ordCtx_ren_wf` / `aux_ordNonChild_defAux`,
  `aux_ordNonChild`, `aux_ordChild`, `aux_targetNoHere`.
- §3: `aux_recField_valid`, `auxRecTargetIdx`, `auxRecTargetMatch`.
- §4: `nestedCtorValid`, `cert_child_exit`, `cert_rec_exit`, `cert_rec_key_sibling`,
  `cert_rec_key_aux_spec`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Leap.SessionTheory
open Layered.Check (localTeleMap)

/-! ### 0. Reusable helpers: `LevelsIn`, `openToDExpr`, `reads_collapse_ord`, `defAuxOrdCtx_wf` -/

private theorem ulevel_denotes_paramsIn_cv {ps : List Name} {u : ULevel} {l : Level ps.length}
    (h : ULevel.Denotes ps u l) : ULevel.ParamsIn ps u := by
  induction h with
  | zero => trivial
  | succ _ ih => exact ih
  | max _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | imax _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | param i => exact List.getElem_mem i.isLt

private theorem reads_levelsIn_cv {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n} (hr : Reads E R ρ ps hnd Ξ φ t e) :
    Term.LevelsIn ps t := by
  induction hr with
  | bound _ | free _ | natLit _ | strLit _ => trivial
  | sort hu => exact ulevel_denotes_paramsIn_cv hu
  | const hls hhd =>
    clear hhd
    intro l hl
    induction hls with
    | nil => cases hl
    | cons hu _ ih =>
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact ulevel_denotes_paramsIn_cv hu
      · exact ih hl'
  | app _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ _ _ _ _ _ _ _ ihs => exact ihs

private theorem ulevel_paramsIn_subst_cv {ps_r ps : List Name} {us : List ULevel}
    (hlen : us.length = ps_r.length) (hus : ∀ u ∈ us, ULevel.ParamsIn ps u) :
    ∀ {l : ULevel}, ULevel.ParamsIn ps_r l → ULevel.ParamsIn ps (l.subst ps_r us)
  | .zero, _ => trivial
  | .succ l, h => ulevel_paramsIn_subst_cv hlen hus (l := l) h
  | .max a b, ⟨ha, hb⟩ =>
    ⟨ulevel_paramsIn_subst_cv hlen hus (l := a) ha, ulevel_paramsIn_subst_cv hlen hus (l := b) hb⟩
  | .imax a b, ⟨ha, hb⟩ =>
    ⟨ulevel_paramsIn_subst_cv hlen hus (l := a) ha, ulevel_paramsIn_subst_cv hlen hus (l := b) hb⟩
  | .param x, h => by
    simp only [ULevel.subst]
    cases hidx : ps_r.idxOf? x with
    | none => exact absurd h (List.idxOf?_eq_none_iff.mp hidx)
    | some k =>
      have hk : k < us.length := by
        have := (List.idxOf?_eq_some_iff.mp hidx).1; omega
      simp only [List.getElem?_eq_getElem hk, Option.getD_some]
      exact hus _ (List.getElem_mem hk)

private theorem term_levelsIn_toOpen_substLevels_cv {ps_r ps : List Name} {us : List ULevel}
    {priv : Nat → Name} (hlen : us.length = ps_r.length)
    (hus : ∀ u ∈ us, ULevel.ParamsIn ps u) :
    ∀ {t : Term}, Term.LevelsIn ps_r t →
      Term.LevelsIn ps (OpenTerm.close priv (t.toOpen.substLevels ps_r us))
  | .bound _, _ => trivial
  | .free _, _ => trivial
  | .sort l, h => ulevel_paramsIn_subst_cv hlen hus h
  | .const _ ls, h => by
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨u, hu, rfl⟩ := hl
    exact ulevel_paramsIn_subst_cv hlen hus (h u hu)
  | .app f a, ⟨hf, ha⟩ =>
    ⟨term_levelsIn_toOpen_substLevels_cv hlen hus (t := f) hf,
     term_levelsIn_toOpen_substLevels_cv hlen hus (t := a) ha⟩
  | .lam t b, ⟨ht, hb⟩ =>
    ⟨term_levelsIn_toOpen_substLevels_cv hlen hus (t := t) ht,
     term_levelsIn_toOpen_substLevels_cv hlen hus (t := b) hb⟩
  | .pi t b, ⟨ht, hb⟩ =>
    ⟨term_levelsIn_toOpen_substLevels_cv hlen hus (t := t) ht,
     term_levelsIn_toOpen_substLevels_cv hlen hus (t := b) hb⟩
  | .letE t v b, ⟨ht, hv, hb⟩ =>
    ⟨term_levelsIn_toOpen_substLevels_cv hlen hus (t := t) ht,
     term_levelsIn_toOpen_substLevels_cv hlen hus (t := v) hv,
     term_levelsIn_toOpen_substLevels_cv hlen hus (t := b) hb⟩
  | .proj _ _ s, hs => term_levelsIn_toOpen_substLevels_cv hlen hus (t := s) hs
  | .natLit _, _ => trivial
  | .strLit _, _ => trivial

private theorem openTerm_levelsIn_mapVars_cv {ps : List Name} {priv : Nat → Name}
    {fb : Nat → Nat → OpenTerm} {ff : Nat → Nat → OpenTerm}
    (hfb : ∀ d i, Term.LevelsIn ps (OpenTerm.close priv (fb d i)))
    (hff : ∀ d x, Term.LevelsIn ps (OpenTerm.close priv (ff d x))) :
    ∀ {t : OpenTerm} (d : Nat),
      Term.LevelsIn ps (OpenTerm.close priv t) →
      Term.LevelsIn ps (OpenTerm.close priv (t.mapVars fb ff d))
  | .bound i, d, _ => hfb d i
  | .free x, d, _ => hff d x
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .app f a, d, ⟨h1, h2⟩ =>
    ⟨openTerm_levelsIn_mapVars_cv hfb hff (t := f) d h1,
     openTerm_levelsIn_mapVars_cv hfb hff (t := a) d h2⟩
  | .lam t b, d, ⟨h1, h2⟩ =>
    ⟨openTerm_levelsIn_mapVars_cv hfb hff (t := t) d h1,
     openTerm_levelsIn_mapVars_cv hfb hff (t := b) (d + 1) h2⟩
  | .pi t b, d, ⟨h1, h2⟩ =>
    ⟨openTerm_levelsIn_mapVars_cv hfb hff (t := t) d h1,
     openTerm_levelsIn_mapVars_cv hfb hff (t := b) (d + 1) h2⟩
  | .letE t v b, d, ⟨h1, h2, h3⟩ =>
    ⟨openTerm_levelsIn_mapVars_cv hfb hff (t := t) d h1,
     openTerm_levelsIn_mapVars_cv hfb hff (t := v) d h2,
     openTerm_levelsIn_mapVars_cv hfb hff (t := b) (d + 1) h3⟩
  | .proj _ _ s, d, h => openTerm_levelsIn_mapVars_cv hfb hff (t := s) d h
  | .natLit _, _, _ => trivial
  | .strLit _, _, _ => trivial

private theorem openTerm_levelsIn_shift_cv {ps : List Name} {priv : Nat → Name}
    {t : OpenTerm} (k : Nat) (ht : Term.LevelsIn ps (OpenTerm.close priv t)) :
    Term.LevelsIn ps (OpenTerm.close priv (t.shift k)) :=
  openTerm_levelsIn_mapVars_cv (fun _ _ => by dsimp [OpenTerm.close, Term.LevelsIn])
    (fun _ _ => by dsimp [OpenTerm.close, Term.LevelsIn]) 0 ht

private theorem openTerm_levelsIn_substOne_cv {ps : List Name} {priv : Nat → Name} {v : OpenTerm}
    (hv : Term.LevelsIn ps (OpenTerm.close priv v)) {t : OpenTerm} (d : Nat)
    (ht : Term.LevelsIn ps (OpenTerm.close priv t)) :
    Term.LevelsIn ps (OpenTerm.close priv (t.substOne v d)) :=
  openTerm_levelsIn_mapVars_cv
    (fun d' i => by
      by_cases h1 : i < d'
      · simp [h1, OpenTerm.close, Term.LevelsIn]
      · by_cases h2 : i = d'
        · simp [h2]; exact openTerm_levelsIn_shift_cv d' hv
        · simp [h1, h2, OpenTerm.close, Term.LevelsIn])
    (fun _ _ => by dsimp [OpenTerm.close, Term.LevelsIn]) d ht

private theorem openTerm_levelsIn_apps_iff_cv {ps : List Name} {priv : Nat → Name} :
    ∀ {f : OpenTerm} {xs : List OpenTerm},
      Term.LevelsIn ps (OpenTerm.close priv (f.apps xs)) ↔
        Term.LevelsIn ps (OpenTerm.close priv f) ∧
        ∀ x ∈ xs, Term.LevelsIn ps (OpenTerm.close priv x)
  | _, [] => by simp [OpenTermH.apps]
  | f, x :: xs => by
    constructor
    · intro h
      have ⟨hfx, hxs⟩ := (openTerm_levelsIn_apps_iff_cv (f := .app f x) (xs := xs)).mp h
      exact ⟨hfx.1, fun z hz => (List.mem_cons.mp hz).elim (fun hEq => hEq ▸ hfx.2) (hxs z)⟩
    · intro ⟨hf, hxs⟩
      exact (openTerm_levelsIn_apps_iff_cv (f := .app f x) (xs := xs)).mpr
        ⟨⟨hf, hxs x (List.mem_cons_self ..)⟩, fun z hz => hxs z (List.mem_cons_of_mem _ hz)⟩

private theorem openTerm_levelsIn_spine_cv {ps : List Name} {priv : Nat → Name} {e : OpenTerm}
    (h : Term.LevelsIn ps (OpenTerm.close priv e)) :
    Term.LevelsIn ps (OpenTerm.close priv e.spine.1) ∧
    ∀ x ∈ e.spine.2, Term.LevelsIn ps (OpenTerm.close priv x) :=
  openTerm_levelsIn_apps_iff_cv.mp (by rw [openTermH_spine_apps_eq e]; exact h)

private theorem exposeStepCanon_levelsIn_cv {rows₀ : List Row} {ps : List Name} {priv : Nat → Name}
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false → Term.LevelsIn r.params v)
    {x y : OpenTerm} (hstep : ExposeStepCanon rows₀ x y)
    (hx : Term.LevelsIn ps (OpenTerm.close priv x)) :
    Term.LevelsIn ps (OpenTerm.close priv y) := by
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨n, us, rest, r, v, h, hsp, hr, _, hkind, hun, hpa, hlen, rfl⟩
  · have ⟨h1, h2⟩ := openTerm_levelsIn_spine_cv hx
    rw [hsp] at h1 h2
    have hv : Term.LevelsIn ps (OpenTerm.close priv v) := h2 v (List.mem_cons_self ..)
    have hrest : ∀ z ∈ rest, Term.LevelsIn ps (OpenTerm.close priv z) :=
      fun z hz => h2 z (List.mem_cons_of_mem _ hz)
    exact openTerm_levelsIn_apps_iff_cv.mpr
      ⟨openTerm_levelsIn_substOne_cv hv 0 h1.2, hrest⟩
  · have ⟨h1, h2⟩ := openTerm_levelsIn_spine_cv hx
    rw [hsp] at h1 h2
    exact openTerm_levelsIn_apps_iff_cv.mpr
      ⟨openTerm_levelsIn_substOne_cv h1.2.1 0 h1.2.2, h2⟩
  · have ⟨h1, h2⟩ := openTerm_levelsIn_spine_cv hx
    rw [hsp] at h1 h2
    have hus : ∀ u ∈ us, ULevel.ParamsIn ps u := h1
    have hv_lvl := hrows r hr v h hkind hun hpa
    exact openTerm_levelsIn_apps_iff_cv.mpr
      ⟨term_levelsIn_toOpen_substLevels_cv hlen hus hv_lvl, h2⟩

private theorem unannotatesT_levelsIn_cv {unary binary ps : List Name} {priv : Nat → Name}
    {x y : OpenTerm} (hu : UnannotatesT unary binary x y)
    (hx : Term.LevelsIn ps (OpenTerm.close priv x)) :
    Term.LevelsIn ps (OpenTerm.close priv y) := by
  induction hu with
  | done _ => exact hx
  | @strip x₁ x₂ _ hga _ ih =>
    apply ih
    have hsp := (openTerm_levelsIn_spine_cv hx).2
    have hmem : x₂ ∈ x₁.spine.2 := by
      unfold OpenTerm.gadgetArg at hga
      split at hga
      · rename_i heq
        rw [heq]; split at hga <;> simp_all
      · rename_i heq
        rw [heq]; split at hga <;> simp_all
      · cases hga
    exact hsp x₂ hmem

private theorem canonWalk_levelsIn_cv {rows₀ : List Row} {unary binary ps : List Name}
    {priv : Nat → Name}
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false → Term.LevelsIn r.params v)
    {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : CanonWalk rows₀ unary binary x bs z)
    (hx : Term.LevelsIn ps (OpenTerm.close priv x)) :
    (∀ p ∈ bs, Term.LevelsIn ps (OpenTerm.close priv p.2)) ∧
    Term.LevelsIn ps (OpenTerm.close priv z) := by
  induction hw with
  | done => exact ⟨(fun _ h => by cases h), hx⟩
  | expose hstep _ ih => exact ih (exposeStepCanon_levelsIn_cv hrows hstep hx)
  | @peel A A' B i bs' z hu _ ih =>
    have hA : Term.LevelsIn ps (OpenTerm.close priv A') := unannotatesT_levelsIn_cv hu hx.1
    have hB : Term.LevelsIn ps (OpenTerm.close priv (B.substOne (.free i) 0)) :=
      openTerm_levelsIn_substOne_cv (v := .free i) trivial 0 hx.2
    obtain ⟨hbs, hz⟩ := ih hB
    exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun hEq => hEq ▸ hA) (hbs p), hz⟩

/-- Close an `OpenTerm` whose free variables all lie in `xs` back into a `DExpr SessionHead`,
inverse to `openAtDepth 0 xs ∘ dexprToOpen`. -/
def openToDExpr (xs : List Nat) (d : Nat) : OpenTerm → DExpr SessionHead
  | .bound i => .bound i
  | .free x =>
      match xs.idxOf? x with
      | some j => .bound (d + (xs.length - 1 - j))
      | none => .bound 0
  | .sort l => .sort l.toRaw
  | .const hd ls => .const hd (ls.map ULevel.toRaw)
  | .app f a => .app (openToDExpr xs d f) (openToDExpr xs d a)
  | .lam t b => .lam (openToDExpr xs d t) (openToDExpr xs (d + 1) b)
  | .pi t b => .pi (openToDExpr xs d t) (openToDExpr xs (d + 1) b)
  | .letE t v b => .letE (openToDExpr xs d t) (openToDExpr xs d v) (openToDExpr xs (d + 1) b)
  | .proj o i s => .proj o i (openToDExpr xs d s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

private theorem openAtDepth_openToDExpr_aux (xs : List Nat) :
    ∀ (t : OpenTerm) (d : Nat), t.ClosedAt d → ScopedT xs t →
      (dexprToOpen (openToDExpr xs d t)).mapVars
        (fun d' i =>
          if h : 0 + d' ≤ i ∧ i - (0 + d') < xs.length then
            .free (xs[xs.length - 1 - (i - (0 + d'))]'(by omega))
          else .bound i)
        (fun _ x => .free x) d = t
  | .bound i, d, hcl, _ => by
    dsimp [OpenTermH.ClosedAt] at hcl
    change (if h : 0 + d ≤ i ∧ i - (0 + d) < xs.length then _ else OpenTermH.bound i) = OpenTermH.bound i
    rw [dite_eq_right (by omega)]
  | .free x, d, _, hsc => by
    have hx : x ∈ xs := hsc
    obtain ⟨j, hidx⟩ : ∃ j, xs.idxOf? x = some j := by
      cases h : xs.idxOf? x with
      | none => exact absurd hx (List.idxOf?_eq_none_iff.mp h)
      | some j => exact ⟨j, rfl⟩
    have hj_lt : j < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
    have hj_eq : xs[j]'hj_lt = x := (List.idxOf?_eq_some_iff.mp hidx).2.1
    simp only [openToDExpr, hidx, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars]
    have hcond : 0 + d ≤ d + (xs.length - 1 - j) ∧ d + (xs.length - 1 - j) - (0 + d) < xs.length := by omega
    change (if h : 0 + d ≤ d + (xs.length - 1 - j) ∧ d + (xs.length - 1 - j) - (0 + d) < xs.length then
      OpenTermH.free (xs[xs.length - 1 - (d + (xs.length - 1 - j) - (0 + d))]'(by omega)) else _) = _
    rw [dite_eq_left hcond]
    congr 1
    have hsub : xs.length - 1 - (d + (xs.length - 1 - j) - (0 + d)) = j := by omega
    simp only [hsub]; exact hj_eq
  | .sort l, _, _, _ => by
    simp only [openToDExpr, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, ULevel.ofRaw_toRaw]
  | .const hd ls, _, _, _ => by
    simp only [openToDExpr, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, List.map_map]
    have hcomp : ULevel.ofRaw ∘ ULevel.toRaw = id := funext ULevel.ofRaw_toRaw
    rw [hcomp, List.map_id]
  | .app f a, d, ⟨hf, ha⟩, ⟨h1, h2⟩ =>
    congrArg₂ OpenTermH.app (openAtDepth_openToDExpr_aux xs f d hf h1)
      (openAtDepth_openToDExpr_aux xs a d ha h2)
  | .lam t b, d, ⟨ht, hb⟩, ⟨h1, h2⟩ =>
    congrArg₂ OpenTermH.lam (openAtDepth_openToDExpr_aux xs t d ht h1)
      (openAtDepth_openToDExpr_aux xs b (d + 1) hb h2)
  | .pi t b, d, ⟨ht, hb⟩, ⟨h1, h2⟩ =>
    congrArg₂ OpenTermH.pi (openAtDepth_openToDExpr_aux xs t d ht h1)
      (openAtDepth_openToDExpr_aux xs b (d + 1) hb h2)
  | .letE t v b, d, ⟨ht, hv, hb⟩, ⟨h1, h2, h3⟩ => by
    change OpenTermH.letE _ _ _ = OpenTermH.letE t v b
    rw [openAtDepth_openToDExpr_aux xs t d ht h1,
        openAtDepth_openToDExpr_aux xs v d hv h2,
        openAtDepth_openToDExpr_aux xs b (d + 1) hb h3]
  | .proj o i s, d, hs, hsc =>
    congrArg (OpenTermH.proj o i) (openAtDepth_openToDExpr_aux xs s d hs hsc)
  | .natLit _, _, _, _ => rfl
  | .strLit _, _, _, _ => rfl

private theorem openAtDepth_openToDExpr {xs : List Nat} {t : OpenTerm}
    (hcl : t.ClosedAt 0) (hsc : ScopedT xs t) :
    openAtDepth 0 xs (dexprToOpen (openToDExpr xs 0 t)) = t :=
  openAtDepth_openToDExpr_aux xs t 0 hcl hsc

private theorem closedAt_openToDExpr_aux (xs : List Nat) :
    ∀ (t : OpenTerm) (d : Nat), t.ClosedAt d → ScopedT xs t →
      (dexprToOpen (openToDExpr xs d t)).ClosedAt (d + xs.length)
  | .bound i, d, hcl, _ => by
    dsimp [openToDExpr, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at hcl ⊢; omega
  | .free x, d, _, hsc => by
    have hx : x ∈ xs := hsc
    cases hidx : xs.idxOf? x with
    | none => exact absurd hx (List.idxOf?_eq_none_iff.mp hidx)
    | some j =>
      have hj : j < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
      simp only [openToDExpr, hidx, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt]; omega
  | .sort _, _, _, _ => trivial
  | .const _ _, _, _, _ => trivial
  | .app f a, d, ⟨hf, ha⟩, ⟨h1, h2⟩ =>
    ⟨closedAt_openToDExpr_aux xs f d hf h1, closedAt_openToDExpr_aux xs a d ha h2⟩
  | .lam t b, d, ⟨ht, hb⟩, ⟨h1, h2⟩ => by
    have heq : d + 1 + xs.length = d + xs.length + 1 := by omega
    exact ⟨closedAt_openToDExpr_aux xs t d ht h1, heq ▸ closedAt_openToDExpr_aux xs b (d + 1) hb h2⟩
  | .pi t b, d, ⟨ht, hb⟩, ⟨h1, h2⟩ => by
    have heq : d + 1 + xs.length = d + xs.length + 1 := by omega
    exact ⟨closedAt_openToDExpr_aux xs t d ht h1, heq ▸ closedAt_openToDExpr_aux xs b (d + 1) hb h2⟩
  | .letE t v b, d, ⟨ht, hv, hb⟩, ⟨h1, h2, h3⟩ => by
    have heq : d + 1 + xs.length = d + xs.length + 1 := by omega
    exact ⟨closedAt_openToDExpr_aux xs t d ht h1, closedAt_openToDExpr_aux xs v d hv h2,
      heq ▸ closedAt_openToDExpr_aux xs b (d + 1) hb h3⟩
  | .proj _ _ s, d, hs, hsc => closedAt_openToDExpr_aux xs s d hs hsc
  | .natLit _, _, _, _ => trivial
  | .strLit _, _, _, _ => trivial

private theorem levelsIn_openToDExpr {ps : List Name} {priv : Nat → Name} (xs : List Nat) :
    ∀ (t : OpenTerm) (d : Nat),
      Term.LevelsIn ps (OpenTerm.close priv t) →
      Term.LevelsIn ps (dexprToTerm priv (openToDExpr xs d t))
  | .bound _, _, _ => trivial
  | .free x, _, _ => by
    simp only [openToDExpr]
    cases xs.idxOf? x <;> trivial
  | .sort l, _, h => by
    simpa [openToDExpr, dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close, ULevel.ofRaw_toRaw] using h
  | .const hd ls, _, h => by
    simp only [openToDExpr, dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close, List.map_map]
    have hcomp : ULevel.ofRaw ∘ ULevel.toRaw = id := funext ULevel.ofRaw_toRaw
    rw [hcomp, List.map_id]
    exact h
  | .app f a, d, ⟨hf, ha⟩ =>
    ⟨levelsIn_openToDExpr xs f d hf, levelsIn_openToDExpr xs a d ha⟩
  | .lam t b, d, ⟨ht, hb⟩ =>
    ⟨levelsIn_openToDExpr xs t d ht, levelsIn_openToDExpr xs b (d + 1) hb⟩
  | .pi t b, d, ⟨ht, hb⟩ =>
    ⟨levelsIn_openToDExpr xs t d ht, levelsIn_openToDExpr xs b (d + 1) hb⟩
  | .letE t v b, d, ⟨ht, hv, hb⟩ =>
    ⟨levelsIn_openToDExpr xs t d ht, levelsIn_openToDExpr xs v d hv, levelsIn_openToDExpr xs b (d + 1) hb⟩
  | .proj _ _ s, d, hs => levelsIn_openToDExpr xs s d hs
  | .natLit _, _, _ => trivial
  | .strLit _, _, _ => trivial

/-- Open-term wrapper around `specOpen_reads`: transports any `ClosedAt 0 ∧ ScopedT (P_K ++ fieldIds_K)`
open term reading in `P.E` to its `specOpen` reading in `defAuxEnv`. -/
private theorem specOpen_reads_open {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) {kLevels : List Name} (hndK : kLevels.Nodup)
    (hkl : kLevels.length = (bev.entry a).J.nlevels)
    (hus : List.Forall₂ (ULevel.Denotes syn.universes)
      ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)
      (List.ofFn fun j => (bev.entry a).us (j.cast hkl)))
    {k : Nat} {Δ_K : Ctx P.ζ (bev.entry a).J.nlevels (bev.entry a).J.nparams ((bev.entry a).J.nparams + k)}
    (hΔ_K : TeleWF P.E (fun _ => True) (P.E.get (bev.entry a).η).block.params Δ_K)
    {t : OpenTerm} (ht_cl : t.ClosedAt 0)
    {P_K fieldIds_K fieldIds_b : List Nat} (hPK : P_K.length = (bev.entry a).J.nparams)
    (hfk : fieldIds_K.length = k) (hfb : fieldIds_b.length = k)
    (ht_sc : ScopedT (P_K ++ fieldIds_K) t)
    (hnd_K : (P_K ++ fieldIds_K).Nodup) (hnd_b : (syn.P.map Prod.fst ++ fieldIds_b).Nodup)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat)
    (hθ : ∀ q : Fin (bev.entry a).J.nparams,
      θ (P_K[q.val]'(by omega)) = some (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by
        have h := (bev.reads.2.2.2.2.2.1 a).2.2.1; simp only [List.length_map] at h; omega))))
    (hθ_none : ∀ x ∈ fieldIds_K, θ x = none)
    (hfl : ∀ j : Fin k, fl (fieldIds_K[j.val]'(by omega)) = fieldIds_b[j.val]'(by omega))
    {e_K T_K : Expr P.ζ kLevels.length ((bev.entry a).J.nparams + k)}
    (hrK : Reads P.E .all P.ρ kLevels hndK
      (LocalTele.ofCtx (hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)))
      (localMapT (P_K ++ fieldIds_K) ((bev.entry a).J.nparams + k))
      (OpenTerm.close bev.priv t) e_K)
    (hty : P.E[hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)] ⊢ e_K : T_K) :
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    let Ξ_pub := LocalTele.ofCtx
      (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us}))
    let Ξ_def := localTeleMap (pubToDefAux P b syn bev).sigs Ξ_pub
    let t_spec := specOpen kLevels ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw) θ fl t
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ_def
      (localMapT (syn.P.map Prod.fst ++ fieldIds_b) (bev.fe.np + k))
      (OpenTerm.close bev.priv t_spec)
      ((((e_K.map prePub){hkl ▸ e.us}).subst (Subst.liftN e.d k)).map (pubToDefAux P b syn bev).sigs) := by
  let d := openToDExpr (P_K ++ fieldIds_K) 0 t
  have hopen : openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d) = t :=
    openAtDepth_openToDExpr ht_cl ht_sc
  have hd_cl : (dexprToOpen d).ClosedAt ((bev.entry a).J.nparams + k) := by
    have h := closedAt_openToDExpr_aux (P_K ++ fieldIds_K) t 0 ht_cl ht_sc
    simpa [List.length_append, hPK, hfk] using h
  have hd_lvl : Term.LevelsIn kLevels (dexprToTerm bev.priv d) :=
    levelsIn_openToDExpr (P_K ++ fieldIds_K) t 0 (reads_levelsIn_cv hrK)
  have hres := specOpen_reads hlay a hndK hkl hus hΔ_K hd_cl hd_lvl hPK hfk hfb hnd_K hnd_b
    θ fl hθ hθ_none hfl (by rwa [hopen]) hty
  simpa only [hopen] using hres

private theorem ordinaryTeleAux_teleWF_cv {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) (hE : EnvWF E)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (k : Nat) (hk : k ≤ (ι.ctors s c).nfields) :
    TeleWF E (fun _ => True) (E.get η).block.params
      (((E.get η).block.ctors s c).ordinaryTeleAux k hk) := by
  obtain ⟨ζ₀, E₀, I₀, pre₀, rfl, _, hI₀, _, _⟩ := hE.inductiveWF η
  have hblk : (E.get (Head.here.map pre₀.sigs)).block = (I₀.map (.step .refl)).map pre₀.sigs := by
    have h := Env.get_map pre₀ Head.here
    rw [h]; rfl
  have h0 : TeleWF E₀ (fun _ => True) I₀.params ((I₀.ctors s c).ordinaryTeleAux k hk) :=
    (hI₀.ctors s c).ordinaryTeleAux k hk |>.mono (fun _ => trivial)
  have h1 := (h0.map (Env.Prefix.step .refl)).map pre₀
  rw [hblk]
  simpa [Inductive.map, Ctor.map, Ctor.ordinaryTeleAux_map, Env.Prefix.sigs] using h1

/-- `defAuxOrdCtx` is well-formed in `defAuxEnv`. -/
private theorem defAuxOrdCtx_wf {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c k hk] ⊢ ok := by
  let e := bev.entry a
  let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _)
  have hprePubSigs : prePubEnv.sigs = famAxPrefix P.ζ syn.universes.length b.types.length :=
    axEnvPrefix_sigs P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
      b.types.length (Nat.le_refl _)
  have hΓ_base : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ ok := by
    have hm := (bev.fe.params_wf.map prePubEnv).appendCtxWF .nil
    rw [hprePubSigs] at hm
    simpa [Leap.SessionTheory.FormerEv.paramsUp] using hm
  have hblkPub : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
      (P.E.get e.η).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
    have h := Env.get_map prePubEnv e.η
    rw [hprePubSigs] at h
    rw [h]; cases P.E.get e.η; rfl
  have hdwf : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ e.d ⊣
      (((P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}) := by
    have h := entryEv_d_substWF P b syn bev a
    dsimp only at h
    rwa [hblkPub] at h
  have hΔ_K := ordinaryTeleAux_teleWF_cv e.η P.wf e.sort c k hk
  have hΔ_pub : TeleWF bev.fe.pubEnv (fun _ => True)
      (((P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us})
      (((((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux k hk).map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}) := by
    have h1 := (hΔ_K.map prePubEnv).instLevel (Q := fun _ => True) e.us fun _ => trivial
    rwa [hprePubSigs] at h1
  have hpubWF : bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++
      Ctx.substN e.d k (((((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux k hk).map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us})] ⊢ ok :=
    (hΔ_pub.substitution hdwf).appendCtxWF hΓ_base
  exact hpubWF.map (pubToDefAux P b syn bev)

/-- Parameter substitution well-formedness in any `defAuxEnv` context extending
`(bev.fe.paramsUp b.types.length).map (pubToDefAux ...).sigs` by a telescope `Δ`. -/
private theorem defAux_paramWF_of_ext {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {k : Nat}
    {Δ : Ctx (defAuxSigs P b syn) syn.universes.length bev.fe.np (bev.fe.np + k)}
    (hΓ : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs ++ Δ] ⊢ ok) :
    (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs ++ Δ] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs := by
  have hbase : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢
      Subst.id ⊣ (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs := by
    have h1 : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢ ok := by
      let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)
      have hprePubSigs : prePubEnv.sigs = famAxPrefix P.ζ syn.universes.length b.types.length :=
        axEnvPrefix_sigs P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
          b.types.length (Nat.le_refl _)
      have hm := (bev.fe.params_wf.map prePubEnv).appendCtxWF .nil
      rw [hprePubSigs] at hm
      exact (show bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ ok by
        simpa [Leap.SessionTheory.FormerEv.paramsUp] using hm).map (pubToDefAux P b syn bev)
    exact SubstWF.id h1
  induction Δ using Tele.addInduction with
  | nil => exact hbase
  | snoc k' Δ' A ih =>
    cases hΓ with
    | snoc hΓ' _ =>
      have hsub := ih hΓ'
      intro q
      have hq := (hsub q).wk A
      have hqlt : q.val < bev.fe.np + k' := Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)
      have hvarEq : (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
          Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + k')).wk =
          Expr.var ⟨q.val, by omega⟩ := by
        simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, hqlt]
      rw [hvarEq] at hq
      have htyEq : (Expr.subst (n := bev.fe.np + k')
          (fun q' : Fin bev.fe.np => .var ⟨q'.val, Nat.lt_of_lt_of_le q'.isLt (Nat.le_add_right _ _)⟩)
          (((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs).get q)).wk =
          Expr.subst (n := bev.fe.np + k' + 1)
          (fun q' : Fin bev.fe.np => .var ⟨q'.val, by omega⟩)
          (((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs).get q) := by
        rw [← Expr.subst_wk, Expr.subst_subst]; congr 1
      rwa [htyEq] at hq

private theorem tele_append_assoc_cv {α : Nat → Type} :
    ∀ {a b c d : Nat} (t₁ : Tele α a b) (t₂ : Tele α b c) (t₃ : Tele α c d),
      (t₁ ++ t₂) ++ t₃ = t₁ ++ (t₂ ++ t₃)
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, t₁, t₂, .snoc t₃ x => congrArg (Tele.snoc · x) (tele_append_assoc_cv t₁ t₂ t₃)

/-- `defAuxOrdCtx` splits as `paramsUp ++ Δ_ord`, so `defAux_paramWF_of_ext` applies to
`defAuxOrdCtx a c k hk ++ Δ`. -/
private theorem defAux_paramWF_ordCtx {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    {m : Nat} {Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + k) (bev.fe.np + k + m)}
    (hΓ : (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c k hk ++ Δ] ⊢ ok) :
    (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c k hk ++ Δ] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs := by
  have hctx : defAuxOrdCtx P b syn bev a c k hk ++ Δ =
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs ++
        ((Ctx.substN (bev.entry a).d k
          (((((P.E.get (bev.entry a).η).block.ctors (bev.entry a).sort c).ordinaryTeleAux k hk).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)){(bev.entry a).us})).map
          (pubToDefAux P b syn bev).sigs ++ Δ) := by
    unfold defAuxOrdCtx
    rw [Ctx.map_append, tele_append_assoc_cv]
  rw [hctx] at hΓ ⊢
  have hcast : bev.fe.np + (k + m) = bev.fe.np + k + m := (Nat.add_assoc _ _ _).symm
  have hgo : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂) (hn1 : bev.fe.np ≤ n₁) (hn2 : bev.fe.np ≤ n₂)
      (Ξ : Ctx (defAuxSigs P b syn) syn.universes.length bev.fe.np n₁),
      ((defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs ++ Ξ] ⊢
        (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt hn1⟩) ⊣
        (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs) →
      (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs ++ Ξ.castEnd h] ⊢
        (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt hn2⟩) ⊣
        (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs := by
    intro n₁ n₂ h hn1 hn2 Ξ hsub; subst h; exact hsub
  have hres := defAux_paramWF_of_ext (k := k + m)
    (Δ := (((Ctx.substN (bev.entry a).d k
          (((((P.E.get (bev.entry a).η).block.ctors (bev.entry a).sort c).ordinaryTeleAux k hk).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)){(bev.entry a).us})).map
          (pubToDefAux P b syn bev).sigs ++ Δ).castEnd hcast.symm))
    (by
      have hcastEq : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂)
          (G : Ctx (defAuxSigs P b syn) syn.universes.length 0 bev.fe.np)
          (Ξ : Ctx (defAuxSigs P b syn) syn.universes.length bev.fe.np n₁),
          ((defAuxEnv P b syn bev)[G ++ Ξ] ⊢ ok) →
          ((defAuxEnv P b syn bev)[G ++ Ξ.castEnd h] ⊢ ok) := by
        intro n₁ n₂ h G Ξ hok; subst h; exact hok
      exact hcastEq hcast.symm _ _ hΓ)
  have h2 := hgo hcast (Nat.le_add_right _ _) (by omega) _ hres
  have hcc : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂)
      (Ξ : Ctx (defAuxSigs P b syn) syn.universes.length bev.fe.np n₂),
      (Ξ.castEnd h.symm).castEnd h = Ξ := fun h _ => by subst h; rfl
  rwa [hcc hcast] at h2

private theorem defAuxOrdCtx_snoc {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    let e := bev.entry a
    let ty_defAux :=
      ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
        (pubToDefAux P b syn bev).sigs
    defAuxOrdCtx P b syn bev a c (f.val + 1) f.isLt =
      (defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)).snoc ty_defAux := by
  rfl

/-! ### 0.2 `reads_collapse_ord`: collapsing clean `expEnv` readings to `P.E[ordCtx]` -/

private theorem subst_liftN_natAdd_cv2 {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (j : Fin k),
      Subst.liftN σ k (Fin.natAdd m j) = .var (Fin.natAdd n j)
  | 0, j => j.elim0
  | k + 1, j => by
    refine Fin.lastCases ?_ ?_ j
    · change (Subst.liftN σ k).lift (Fin.last (m + k)) = .var (Fin.last (n + k))
      rw [Subst.lift_last]
    · intro j'
      have h1 : Fin.natAdd m j'.castSucc = Fin.castSucc (Fin.natAdd m j') := by
        apply Fin.ext; simp
      rw [h1]
      change (Subst.liftN σ k).lift (Fin.castSucc (Fin.natAdd m j')) = _
      rw [Subst.lift_castSucc, subst_liftN_natAdd_cv2 σ k j', Expr.wk, Expr.wkFrom, Expr.rename]
      congr 1; apply Fin.ext; simp

private theorem subst_liftN_castAdd_cv2 {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ (k : Nat) (v : Var m),
      Subst.liftN σ k (Fin.castAdd k v) = (σ v).rename (Fin.castAdd k)
  | 0, v => by
    change σ v = (σ v).rename id
    exact (Expr.rename_id (σ v)).symm
  | k + 1, v => by
    change (Subst.liftN σ k).lift (Fin.castSucc (Fin.castAdd k v)) = _
    rw [Subst.lift_castSucc, subst_liftN_castAdd_cv2 σ k v, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext w; apply Fin.ext
    have hlt : w.val < n + k := by omega
    simp [Ren.comp, Ren.wkFrom, hlt]

private theorem ordBefore_mono_len_cv {ζ : Sigs} {E : Env ζ} {ℓ₀ p r : Nat}
    {fe : FormerEv E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    {m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    (ev.ordBefore m₁).length ≤ (ev.ordBefore m₂).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m' _ ih =>
    by_cases hlt : m' < ev.nf
    · have hs := ev.ordBefore_succ ⟨m', hlt⟩
      change (ev.ordBefore (m' + 1)).length = (ev.ordBefore m').length + if ev.isRec ⟨m', hlt⟩ then 0 else 1 at hs
      cases hrec : ev.isRec ⟨m', hlt⟩
      · rw [hrec] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; exact Nat.le_trans ih (by rw [hs]; omega)
      · rw [hrec] at hs; simp only [↓reduceIte, Nat.add_zero] at hs; exact Nat.le_trans ih (by rw [hs])
    · have heq : ev.ordBefore (m' + 1) = ev.ordBefore m' := by
        unfold CtorEv.ordBefore
        apply List.filter_congr; intro g _
        have hg : g.val < m' := Nat.lt_of_lt_of_le g.isLt (Nat.le_of_not_lt hlt)
        simp [hg, Nat.lt_succ_of_lt hg]
      rw [heq]; exact ih

private theorem collapseSubst_ordField_cv (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ (m : Nat) (hm : m ≤ ev.nf) (g' : Fin ev.nf) (hg' : g'.val < m) (hord : ev.isRec g' = false),
      collapseSubst P ev m hm ⟨fe.np + g'.val, by omega⟩ =
        .var ⟨fe.np + (ev.ordBefore g'.val).length, by
          have hs := ev.ordBefore_succ g'
          have hle := ordBefore_mono_len_cv ev (Nat.succ_le_of_lt hg')
          change (ev.ordBefore (g'.val + 1)).length = (ev.ordBefore g'.val).length + if ev.isRec g' then 0 else 1 at hs
          rw [hord] at hs; simp only [Nat.succ_eq_add_one, Bool.false_eq_true, ↓reduceIte] at hs hle ⊢; omega⟩
  | 0, _, _, hg', _ => absurd hg' (Nat.not_lt_zero _)
  | m + 1, hm, g', hg', hord => by
    have hlt_ord : (ev.ordBefore g'.val).length < (ev.ordBefore (m + 1)).length := by
      have hs := ev.ordBefore_succ g'
      have hle := ordBefore_mono_len_cv ev (Nat.succ_le_of_lt hg')
      change (ev.ordBefore (g'.val + 1)).length = (ev.ordBefore g'.val).length + if ev.isRec g' then 0 else 1 at hs
      rw [hord] at hs; simp only [Nat.succ_eq_add_one, Bool.false_eq_true, ↓reduceIte] at hs hle ⊢; omega
    cases hExit : ev.exit ⟨m, hm⟩ with
    | ordinary O hconv =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      have hfun : collapseSubst P ev (m + 1) hm = fun v =>
          if hv : v.val < fe.np + m then
            (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.castLE (by rw [hlen]; omega))
          else
            .var ⟨fe.np + (ev.ordBefore m).length, by rw [hlen]; omega⟩ := by
        conv_lhs => unfold collapseSubst
        dsimp only; split
        · rfl
        · rename_i hE; rw [hExit] at hE; cases hE
      rw [hfun]
      by_cases hEq : g'.val = m
      · have hnot : ¬ (fe.np + g'.val < fe.np + m) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg Expr.var (Fin.ext (by simp [hEq]))
      · have hlt : fe.np + g'.val < fe.np + m := by omega
        simp only [hlt, ↓reduceDIte]
        rw [collapseSubst_ordField_cv P ev m (Nat.le_of_succ_le hm) g' (by omega) hord]
        rfl
    | recursive arity Δ t κ hΔ hconv =>
      have hne : g'.val ≠ m := by
        intro hEq
        have hrec : ev.isRec g' = true := by
          have hgEq : g' = ⟨m, hm⟩ := Fin.ext hEq
          rw [hgEq]; simp [CtorEv.isRec, hExit]
        rw [hrec] at hord; cases hord
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      have hfun : collapseSubst P ev (m + 1) hm = fun v =>
          if hv : v.val < fe.np + m then
            (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.cast (by rw [hlen]))
          else
            ((Ctx.substN (collapseSubst P ev m (Nat.le_of_succ_le hm)) arity
              (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)).lam
                (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename (Fin.cast (by rw [hlen])) := by
        conv_lhs => unfold collapseSubst
        dsimp only; split
        · rename_i hE; rw [hExit] at hE; cases hE
        · rename_i arity' Δ' _ _ _ _ hE; rw [hExit] at hE; cases hE; rfl
      rw [hfun]
      have hlt : fe.np + g'.val < fe.np + m := by omega
      simp only [hlt, ↓reduceDIte]
      rw [collapseSubst_ordField_cv P ev m (Nat.le_of_succ_le hm) g' (by omega) hord]
      rfl

/-- Field free IDs of the ordinary-exit written fields before `m`. -/
def ordIdsBefore {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length)) (cExp : Fin (ctorsOfT syn.outss j.val))
    (m : Nat) : List Nat :=
  ((bev.ctor j cExp).ordBefore m).map fun g' =>
    ((syn.fields j cExp)[g'.val]'(by rw [← bev.dims_ctor]; exact g'.isLt)).1

private theorem ordBefore_getElem_eq_cv {ζ : Sigs} {E : Env ζ} {ℓ₀ p r : Nat}
    {fe : FormerEv E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    {m : Nat} (g' : Fin ev.nf) (hg' : g'.val < m) (hord : ev.isRec g' = false) :
    ∃ hlt : (ev.ordBefore g'.val).length < (ev.ordBefore m).length,
      (ev.ordBefore m)[(ev.ordBefore g'.val).length]'hlt = g' := by
  have hlt : (ev.ordBefore g'.val).length < (ev.ordBefore m).length := by
    have hs := ev.ordBefore_succ g'
    have hle := ordBefore_mono_len_cv ev (Nat.succ_le_of_lt hg')
    change (ev.ordBefore (g'.val + 1)).length = (ev.ordBefore g'.val).length + if ev.isRec g' then 0 else 1 at hs
    rw [hord] at hs; simp only [Nat.succ_eq_add_one, Bool.false_eq_true, ↓reduceIte] at hs hle ⊢; omega
  refine ⟨hlt, ?_⟩
  have hpref : ev.ordBefore (g'.val + 1) <+: ev.ordBefore m := by
    have hmono : ∀ a b : Nat, a ≤ b → ev.ordBefore a <+: ev.ordBefore b := by
      intro a b hab
      induction hab with
      | refl => exact List.prefix_rfl
      | @step k _ ih =>
        refine ih.trans ?_
        by_cases hk : k < ev.nf
        · have hfin : (List.finRange ev.nf).filter (fun g => decide (g.val < k + 1) && !ev.isRec g) =
              (List.finRange ev.nf).filter (fun g => decide (g.val < k) && !ev.isRec g) ++
              (if !ev.isRec ⟨k, hk⟩ then [⟨k, hk⟩] else []) := by
            have hsplit : List.finRange ev.nf =
                (List.finRange ev.nf).take k ++ [⟨k, hk⟩] ++ (List.finRange ev.nf).drop (k + 1) := by
              have h1 := (List.take_append_drop k (List.finRange ev.nf)).symm
              have h2 : (List.finRange ev.nf).drop k = ⟨k, hk⟩ :: (List.finRange ev.nf).drop (k + 1) := by
                rw [List.drop_eq_getElem_cons (by simp [hk])]
                simp
              rw [h2] at h1
              simpa [List.append_assoc] using h1
            conv_lhs => rw [hsplit]
            conv_rhs => rw [hsplit]
            simp only [List.filter_append, List.filter_cons, List.filter_nil]
            have htake : (List.finRange ev.nf |>.take k).filter (fun g => decide (g.val < k + 1) && !ev.isRec g) =
                (List.finRange ev.nf |>.take k).filter (fun g => decide (g.val < k) && !ev.isRec g) := by
              apply List.filter_congr; intro g hg
              have hglt : g.val < k := by
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
                simp at hi; simp [hi]
              simp [hglt, Nat.lt_succ_of_lt hglt]
            have hdrop1 : (List.finRange ev.nf |>.drop (k + 1)).filter (fun g => decide (g.val < k + 1) && !ev.isRec g) = [] := by
              rw [List.filter_eq_nil_iff]; intro g hg
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
              simp only [List.getElem_drop, List.getElem_finRange]
              simp; omega
            have hdrop2 : (List.finRange ev.nf |>.drop (k + 1)).filter (fun g => decide (g.val < k) && !ev.isRec g) = [] := by
              rw [List.filter_eq_nil_iff]; intro g hg
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
              simp only [List.getElem_drop, List.getElem_finRange]
              simp; omega
            rw [htake, hdrop1, hdrop2]
            cases ev.isRec ⟨k, hk⟩ <;> simp
          change (List.finRange ev.nf).filter (fun g => decide (g.val < k) && !ev.isRec g) <+:
            (List.finRange ev.nf).filter (fun g => decide (g.val < k + 1) && !ev.isRec g)
          rw [hfin]; exact List.prefix_append _ _
        · have heq : ev.ordBefore (k + 1) = ev.ordBefore k := by
            unfold CtorEv.ordBefore; apply List.filter_congr; intro g _
            have hg : g.val < k := Nat.lt_of_lt_of_le g.isLt (Nat.le_of_not_lt hk)
            simp [hg, Nat.lt_succ_of_lt hg]
          rw [heq]
    exact hmono (g'.val + 1) m (Nat.succ_le_of_lt hg')
  have hlast : ev.ordBefore (g'.val + 1) = ev.ordBefore g'.val ++ [g'] := by
    have hsplit : List.finRange ev.nf =
        (List.finRange ev.nf).take g'.val ++ [g'] ++ (List.finRange ev.nf).drop (g'.val + 1) := by
      have h1 := (List.take_append_drop g'.val (List.finRange ev.nf)).symm
      have h2 : (List.finRange ev.nf).drop g'.val = g' :: (List.finRange ev.nf).drop (g'.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [g'.isLt])]
        simp
      rw [h2] at h1
      simpa [List.append_assoc] using h1
    change (List.finRange ev.nf).filter _ = (List.finRange ev.nf).filter _ ++ [g']
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    have htake : (List.finRange ev.nf |>.take g'.val).filter (fun g => decide (g.val < g'.val + 1) && !ev.isRec g) =
        (List.finRange ev.nf |>.take g'.val).filter (fun g => decide (g.val < g'.val) && !ev.isRec g) := by
      apply List.filter_congr; intro g hg
      have hglt : g.val < g'.val := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
        simp at hi; simp [hi]
      simp [hglt, Nat.lt_succ_of_lt hglt]
    have hdrop1 : (List.finRange ev.nf |>.drop (g'.val + 1)).filter (fun g => decide (g.val < g'.val + 1) && !ev.isRec g) = [] := by
      rw [List.filter_eq_nil_iff]; intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      simp only [List.getElem_drop, List.getElem_finRange]; simp; omega
    have hdrop2 : (List.finRange ev.nf |>.drop (g'.val + 1)).filter (fun g => decide (g.val < g'.val) && !ev.isRec g) = [] := by
      rw [List.filter_eq_nil_iff]; intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      simp only [List.getElem_drop, List.getElem_finRange]; simp; omega
    rw [htake, hdrop1, hdrop2, hord]
    simp
  obtain ⟨tail, htail⟩ := hpref
  rw [hlast] at htail
  have hget : ∀ {l : List (Fin ev.nf)} (heq : ev.ordBefore g'.val ++ (g' :: tail) = l)
      (h : (ev.ordBefore g'.val).length < l.length),
      l[(ev.ordBefore g'.val).length]'h = g' := by
    intro l heq h; subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]; simp
  exact hget (by simpa [List.append_assoc] using htail) hlt

private theorem list_idxOf?_eq_of_nodup_getElem_cv {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} (hnd : l.Nodup) {i : Nat} (hi : i < l.length) :
    l.idxOf? (l[i]'hi) = some i := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hi, rfl, fun j hj => ?_⟩
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hEq : (⟨j, by omega⟩ : Fin l.length) = ⟨i, hi⟩ := hinj (by simpa using heq)
  have : j = i := congrArg Fin.val hEq
  omega

private theorem ordIdsBefore_nodup_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {j : Fin (b.types.length + syn.registry.length)}
    {cExp : Fin (ctorsOfT syn.outss j.val)} {m : Nat} (hm : m ≤ (bev.ctor j cExp).nf)
    {extraIds : List Nat}
    (hnd : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extraIds).Nodup) :
    (syn.P.map Prod.fst ++ ordIdsBefore bev j cExp m ++ extraIds).Nodup := by
  have hsub : List.Sublist (ordIdsBefore bev j cExp m) (((syn.fields j cExp).take m).map Prod.fst) := by
    have hmap : ((syn.fields j cExp).take m).map Prod.fst =
        ((List.finRange (bev.ctor j cExp).nf).filter (fun g => decide (g.val < m))).map fun g' =>
          ((syn.fields j cExp)[g'.val]'(by rw [← bev.dims_ctor]; exact g'.isLt)).1 := by
      have hfilt : (List.finRange (bev.ctor j cExp).nf).filter (fun g => decide (g.val < m)) =
          (List.finRange (bev.ctor j cExp).nf).take m := by
        have hsplit := (List.take_append_drop m (List.finRange (bev.ctor j cExp).nf)).symm
        conv_lhs => rw [hsplit]
        rw [List.filter_append]
        have h1 : ((List.finRange (bev.ctor j cExp).nf).take m).filter (fun g => decide (g.val < m)) =
            (List.finRange (bev.ctor j cExp).nf).take m := by
          rw [List.filter_eq_self]; intro g hg
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
          simp at hi; simp [hi]
        have h2 : ((List.finRange (bev.ctor j cExp).nf).drop m).filter (fun g => decide (g.val < m)) = [] := by
          rw [List.filter_eq_nil_iff]; intro g hg
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
          simp
        rw [h1, h2, List.append_nil]
      rw [hfilt]
      apply List.ext_getElem
      · have hlen := bev.dims_ctor j cExp
        simp only [List.length_map, List.length_take, List.length_finRange]; omega
      · intro i hi1 hi2
        have hi3 : i < (bev.ctor j cExp).nf := by
          simp only [List.length_map, List.length_take, List.length_finRange] at hi2; omega
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
        rfl
    rw [hmap]
    unfold ordIdsBefore CtorEv.ordBefore
    apply List.Sublist.map
    have hfilt2 : ∀ (l : List (Fin (bev.ctor j cExp).nf)),
        List.Sublist (l.filter (fun g => decide (g.val < m) && !(bev.ctor j cExp).isRec g))
          (l.filter (fun g => decide (g.val < m))) := by
      intro l; induction l with
      | nil => exact .slnil
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases decide (x.val < m) with
        | false => simpa using ih
        | true =>
          cases (bev.ctor j cExp).isRec x with
          | true => simpa using List.Sublist.cons x ih
          | false => simpa using List.Sublist.cons_cons x ih
    exact hfilt2 _
  have hsubAll : List.Sublist (syn.P.map Prod.fst ++ ordIdsBefore bev j cExp m ++ extraIds)
      (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extraIds) :=
    (List.Sublist.append (List.Sublist.refl _) hsub).append (List.Sublist.refl _)
  exact hnd.sublist hsubAll

/-- Active heads of a block: primary formers and private auxiliary heads. -/
private def blockActiveHeads (b : BlockDecl) (reg : Registry) : List SessionHead :=
  (b.types.map fun t => SessionHead.name t.sig.name) ++
    List.ofFn (fun a : Fin reg.length => SessionHead.priv a.val)

/-- Collapsing a clean (`Avoid_I ∧ Indep_I ∧ AvoidsPriv`) `expEnv` reading to a `P.E[ordCtx]` reading. -/
private theorem reads_collapse_ord {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length)) (cExp : Fin (ctorsOfT syn.outss j.val))
    (m : Nat) (hm : m ≤ (bev.ctor j cExp).nf)
    {k : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + m) (bev.fe.np + m + k)}
    (hΔ_wf : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake (bev.ctor j cExp).Φ m hm) Δ)
    {extraIds : List Nat} (hextraLen : extraIds.length = k)
    (hnd_full : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extraIds).Nodup)
    {t : OpenTerm} (ht_cl : t.ClosedAt 0) (ht_avPriv : t.AvoidsPriv bev.priv)
    (ht_avoid : OpenTerm.mentions (blockActiveHeads b syn.registry) t = false)
    (ht_indep : ∀ x ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m, t.freeIn x = false)
    {e T : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + m + k)}
    (hrd : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor j cExp).Φ m hm ++ Δ))
      (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extraIds)
        (bev.fe.np + m + k))
      (OpenTerm.close bev.priv t) e)
    (hty : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (bev.ctor j cExp).Φ m hm ++ Δ] ⊢ e : T) :
    let ev := bev.ctor j cExp
    Reads P.E .all P.ρ syn.universes bev.universes_nodup
      (LocalTele.ofCtx (ordCtx P ev m hm ++ collapseTele P ev m hm Δ))
      (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j cExp m ++ extraIds)
        (bev.fe.np + (ev.ordBefore m).length + k))
      (OpenTerm.close bev.priv t)
      ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst ((collapseSubst P ev m hm).liftN k)) := by
  intro ev
  have hnp : syn.P.length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq; omega
  have hmlen : ((syn.fields j cExp).take m).length = m := by
    have := bev.dims_ctor j cExp; simp only [List.length_take]; omega
  let xs1 := syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst ++ extraIds
  let xs2 := syn.P.map Prod.fst ++ ordIdsBefore bev j cExp m ++ extraIds
  have hnd2 : xs2.Nodup := ordIdsBefore_nodup_cv hm hnd_full
  have hΓ₁_wf : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ m hm ++ Δ] ⊢ ok :=
    hΔ_wf.appendCtxWF (ev.ctxWF_prefix m hm)
  have ⟨_, hsub_m⟩ := collapseSubst_wf P ev m hm
  have hΔ_ax : TeleWF P.E (fun _ => True)
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ m hm))
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ) :=
    axInst_teleWF (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele_teleWF hΔ_wf)
  have hsub_lift : P.E[ordCtx P ev m hm ++ collapseTele P ev m hm Δ] ⊢
      (collapseSubst P ev m hm).liftN k ⊣
      axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ m hm ++ Δ) := by
    have h1 := SubstEqR.liftN hΔ_ax hsub_m
    rwa [axMapCtx_append]
  have hcl : (OpenTerm.close bev.priv t).ClosedAt 0 := openTerm_close_closedAt bev.priv ht_cl
  have hav : (OpenTerm.close bev.priv t).AvoidsNames fun nm =>
      ∃ j' : Fin (b.types.length + syn.registry.length), nm = expNamesFn b syn bev.priv j' :=
    avoidsPriv_close_avoidsNames P b syn bev t ht_avPriv ht_avoid
  have hExitMatch : ∀ g' : Fin ev.nf, ev.isRec g' = true →
      ∃ t' idx', syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ = .recursive t' idx' := by
    intro g' hrec
    have hexR := bev.reads.2.2.1 j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩
    dsimp only at hexR
    cases hEx : syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ with
    | ordinary =>
      cases hEv : ev.exit g' with
      | ordinary _ _ => simp [CtorEv.isRec, hEv] at hrec
      | recursive _ _ _ _ _ _ => rw [hEx, hEv] at hexR; exact hexR.elim
    | recursive t' idx' => exact ⟨t', idx', rfl⟩
  have hfr_col : (OpenTerm.close bev.priv t).FreeOK fun x =>
      ∀ v₁, localMapT xs1 (bev.fe.np + m + k) x = some v₁ →
        ∃ v₂, localMapT xs2 (bev.fe.np + (ev.ordBefore m).length + k) x = some v₂ ∧
          (collapseSubst P ev m hm).liftN k v₁ = .var v₂ := by
    apply openTerm_close_freeOK bev.priv
    intro x hfx v₁ hloc
    unfold localMapT at hloc
    cases hidx : xs1.idxOf? x with
    | none => rw [hidx] at hloc; cases hloc
    | some idx =>
      simp only [hidx] at hloc
      split at hloc
      · next hlt =>
        cases hloc
        have hltXs1 : idx < xs1.length := (List.idxOf?_eq_some_iff.mp hidx).1
        have hxEq : xs1[idx]'hltXs1 = x := (List.idxOf?_eq_some_iff.mp hidx).2.1
        by_cases h1 : idx < bev.fe.np
        · have hxGet : xs2[idx]'(by simp [xs2, List.length_append, hnp]; omega) = x := by
            have h1' : idx < (syn.P.map Prod.fst).length := by simp [hnp, h1]
            have ha1 : xs1[idx]'hltXs1 = (syn.P.map Prod.fst)[idx]'h1' := by
              dsimp only [xs1]
              rw [List.getElem_append_left (by simp [hnp]; omega), List.getElem_append_left h1']
            have ha2 : xs2[idx]'(by simp [xs2, List.length_append, hnp]; omega) = (syn.P.map Prod.fst)[idx]'h1' := by
              dsimp only [xs2]
              rw [List.getElem_append_left (by simp [hnp]; omega), List.getElem_append_left h1']
            rw [ha2, ← ha1, hxEq]
          have hidx2 : xs2.idxOf? x = some idx := by
            rw [← hxGet]; exact list_idxOf?_eq_of_nodup_getElem_cv hnd2 _
          refine ⟨⟨idx, by omega⟩, by simp [localMapT, hidx2, show idx < bev.fe.np + (ev.ordBefore m).length + k by omega], ?_⟩
          have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) = (⟨idx, by omega⟩ : Var (bev.fe.np + m)).castAdd k := Fin.ext rfl
          rw [hv1, subst_liftN_castAdd_cv2, collapseSubst_param P ev m hm ⟨idx, h1⟩]
          rfl
        · by_cases h2 : idx < bev.fe.np + m
          · let g' : Fin ev.nf := ⟨idx - bev.fe.np, by dsimp [ev]; omega⟩
            have hord : ev.isRec g' = false := by
              by_contra hne
              have hrec : ev.isRec g' = true := Bool.eq_true_of_not_eq_false hne
              obtain ⟨t', idx', hex⟩ := hExitMatch g' hrec
              have hg'Lt : g'.val < (syn.fields j cExp).length := by rw [← bev.dims_ctor]; exact g'.isLt
              have hxsGet : xs1[idx]'hltXs1 = ((syn.fields j cExp)[g'.val]'hg'Lt).1 := by
                have hlen1 : idx < (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst).length := by
                  simp only [List.length_append, List.length_map, hnp, hmlen]; omega
                dsimp only [xs1]
                rw [List.getElem_append_left hlen1, List.getElem_append_right (by simp [hnp]; omega)]
                simp [hnp, g']
              have hxF : x = ((syn.fields j cExp)[g'.val]'hg'Lt).1 := by rw [← hxEq, hxsGet]
              have hxMem : x ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) m := by
                unfold recIdsBeforeT; rw [List.mem_filterMap]
                refine ⟨⟨g'.val, hg'Lt⟩, List.mem_finRange _, ?_⟩
                have hg'm : g'.val < m := by dsimp [g']; omega
                simp [hg'm, hex, hxF]
              have hfFalse := ht_indep x hxMem
              rw [hfx] at hfFalse; cases hfFalse
            obtain ⟨hltOrd, hgetOrd⟩ := ordBefore_getElem_eq_cv ev (m := m) g' (by dsimp [g']; omega) hord
            let idx2 := bev.fe.np + (ev.ordBefore g'.val).length
            have hltXs2 : idx2 < xs2.length := by
              have hordLen : (ordIdsBefore bev j cExp m).length = (ev.ordBefore m).length := by
                simp [ordIdsBefore, ev]
              simp only [xs2, List.length_append, List.length_map, hnp, hordLen]; omega
            have hxGet2 : xs2[idx2]'hltXs2 = x := by
              have hordLen : (ordIdsBefore bev j cExp m).length = (ev.ordBefore m).length := by
                simp [ordIdsBefore, ev]
              have hlen1 : idx2 < (syn.P.map Prod.fst ++ ordIdsBefore bev j cExp m).length := by
                simp only [List.length_append, List.length_map, hnp, hordLen]; omega
              have hxs1Get : xs1[idx]'hltXs1 = ((syn.fields j cExp)[g'.val]'(by rw [← bev.dims_ctor]; exact g'.isLt)).1 := by
                have hlenA : idx < (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst).length := by
                  simp only [List.length_append, List.length_map, hnp, hmlen]; omega
                dsimp only [xs1]
                rw [List.getElem_append_left hlenA, List.getElem_append_right (by simp [hnp]; omega)]
                simp [hnp, g']
              dsimp only [xs2]
              rw [List.getElem_append_left hlen1, List.getElem_append_right (by simp [hnp, idx2])]
              simp only [ordIdsBefore, List.getElem_map]
              have hsub : idx2 - (syn.P.map Prod.fst).length = (ev.ordBefore g'.val).length := by
                simp [idx2, hnp]
              have hgetOrd' : ((bev.ctor j cExp).ordBefore m)[idx2 - (syn.P.map Prod.fst).length]'(by rw [hsub]; exact hltOrd) = g' := by
                simp only [hsub]; exact hgetOrd
              rw [hgetOrd', ← hxs1Get, hxEq]
            have hidx2 : xs2.idxOf? x = some idx2 := by
              rw [← hxGet2]; exact list_idxOf?_eq_of_nodup_getElem_cv hnd2 hltXs2
            refine ⟨⟨idx2, by omega⟩, by simp [localMapT, hidx2, show idx2 < bev.fe.np + (ev.ordBefore m).length + k by omega], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                (⟨bev.fe.np + g'.val, by dsimp [g']; omega⟩ : Var (bev.fe.np + m)).castAdd k :=
              Fin.ext (by dsimp [g']; omega)
            rw [hv1, subst_liftN_castAdd_cv2, collapseSubst_ordField_cv P ev m hm g' (by dsimp [g']; omega) hord]
            rfl
          · let off := idx - (bev.fe.np + m)
            let idx2 := bev.fe.np + (ev.ordBefore m).length + off
            have hoff : off < extraIds.length := by
              simp only [xs1, List.length_append, List.length_map, hnp, hmlen] at hltXs1; omega
            have hordLen : (ordIdsBefore bev j cExp m).length = (ev.ordBefore m).length := by
              simp [ordIdsBefore, ev]
            have hltXs2 : idx2 < xs2.length := by
              simp only [xs2, List.length_append, List.length_map, hnp, hordLen]; omega
            have hxGet2 : xs2[idx2]'hltXs2 = x := by
              have hge1 : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take m).map Prod.fst).length ≤ idx := by
                simp only [List.length_append, List.length_map, hnp, hmlen]; omega
              have hge2 : (syn.P.map Prod.fst ++ ordIdsBefore bev j cExp m).length ≤ idx2 := by
                simp only [List.length_append, List.length_map, hnp, hordLen, idx2]; omega
              have ha1 : xs1[idx]'hltXs1 = extraIds[off]'hoff := by
                dsimp only [xs1]; rw [List.getElem_append_right hge1]
                congr 1; simp only [List.length_append, List.length_map, hnp, hmlen]; omega
              have ha2 : xs2[idx2]'hltXs2 = extraIds[off]'hoff := by
                dsimp only [xs2]; rw [List.getElem_append_right hge2]
                congr 1; simp only [List.length_append, List.length_map, hnp, hordLen, idx2]; omega
              rw [ha2, ← ha1, hxEq]
            have hidx2 : xs2.idxOf? x = some idx2 := by
              rw [← hxGet2]; exact list_idxOf?_eq_of_nodup_getElem_cv hnd2 hltXs2
            refine ⟨⟨idx2, by omega⟩, by simp [localMapT, hidx2, show idx2 < bev.fe.np + (ev.ordBefore m).length + k by omega], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                Fin.natAdd (bev.fe.np + m) ⟨off, by omega⟩ :=
              Fin.ext (by simp [off]; omega)
            rw [hv1, subst_liftN_natAdd_cv2]; rfl
      · cases hloc
  exact reads_collapse_gen P (fe := bev.fe) (names := expNamesFn b syn bev.priv)
    (hinj := expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a => (bev.priv_fresh a).2))
    (hfresh := fun j' => by
      cases j' using Fin.addCases with
      | left s => simp only [expNamesFn, Fin.append_left]
                  exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s))
      | right a => simp only [expNamesFn, Fin.append_right]
                   exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1)
    (Ξ₁ := LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ m hm ++ Δ))
    (Ξ₂ := LocalTele.ofCtx (ordCtx P ev m hm ++ collapseTele P ev m hm Δ))
    (σ := (collapseSubst P ev m hm).liftN k) (τ := (collapseSubst P ev m hm).liftN k)
    (φ₁ := localMapT xs1 (bev.fe.np + m + k))
    (φ₂ := localMapT xs2 (bev.fe.np + (ev.ordBefore m).length + k))
    (e := e) (T := T)
    (by rw [localTele_ofCtx_toCtx]; exact hΓ₁_wf)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hsub_lift)
    (by intro v; rw [localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; exact (Expr.subst_id _).symm)
    (fun i hi => by
      simp only [Nat.not_lt_zero] at hi)
    hcl hfr_col hav hrd
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty)

/-! ### 1. `SpecOrigin` walk transport, `MatchedBinder` `CtxEquiv`, and §2.1 setup -/

private def OpenTerm.NoPriv : OpenTerm → Prop
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => True
  | .const (.name _) _ => True
  | .const (.priv _) _ => False
  | .app f a => OpenTerm.NoPriv f ∧ OpenTerm.NoPriv a
  | .lam t b | .pi t b => OpenTerm.NoPriv t ∧ OpenTerm.NoPriv b
  | .letE t v b => OpenTerm.NoPriv t ∧ OpenTerm.NoPriv v ∧ OpenTerm.NoPriv b
  | .proj (.name _) _ s => OpenTerm.NoPriv s
  | .proj (.priv _) _ _ => False

private theorem noPriv_of_mentions_active {b : BlockDecl} {reg : Registry} {t : OpenTerm}
    (hm : OpenTerm.mentions (blockActiveHeads b reg) t = false)
    (hpriv_lt : ∀ a, OpenTerm.mentions [.priv a] t = true → a < reg.length) :
    OpenTerm.NoPriv t := by
  induction t with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => trivial
  | const hd ls =>
    cases hd with
    | name _ => trivial
    | priv a =>
      have hlt : a < reg.length := hpriv_lt a (by simp [OpenTerm.mentions])
      have hmem : SessionHead.priv a ∈ blockActiveHeads b reg :=
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨a, hlt⟩, rfl⟩)
      have hct : (blockActiveHeads b reg).contains (.priv a) = true := List.contains_iff_mem.mpr hmem
      unfold OpenTerm.mentions at hm
      rw [hct] at hm; cases hm
  | app f a ihf iha =>
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    exact ⟨ihf hm.1 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk])),
           iha hm.2 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk]))⟩
  | lam t b iht ihb =>
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    exact ⟨iht hm.1 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk])),
           ihb hm.2 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk]))⟩
  | pi t b iht ihb =>
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    exact ⟨iht hm.1 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk])),
           ihb hm.2 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk]))⟩
  | letE t v b iht ihv ihb =>
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    exact ⟨iht hm.1.1 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk])),
           ihv hm.1.2 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk])),
           ihb hm.2 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk]))⟩
  | proj hd _ s ihs =>
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    cases hd with
    | name _ =>
      exact ihs hm.2 (fun k hk => hpriv_lt k (by simp [OpenTerm.mentions, hk]))
    | priv a =>
      have hlt : a < reg.length := hpriv_lt a (by simp [OpenTerm.mentions])
      have hmem : SessionHead.priv a ∈ blockActiveHeads b reg :=
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨a, hlt⟩, rfl⟩)
      have hct : (blockActiveHeads b reg).contains (.priv a) = true := List.contains_iff_mem.mpr hmem
      have hm1 := hm.1
      rw [hct] at hm1; cases hm1

private theorem noPriv_of_mentions_none {t : OpenTerm}
    (h : ∀ a, OpenTerm.mentions [.priv a] t = false) :
    OpenTerm.NoPriv t := by
  induction t with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => trivial
  | const hd _ =>
    cases hd with
    | name _ => trivial
    | priv a => have := h a; simp [OpenTerm.mentions] at this
  | app f a ihf iha =>
    exact ⟨ihf fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.1,
           iha fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.2⟩
  | lam t b iht ihb =>
    exact ⟨iht fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.1,
           ihb fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.2⟩
  | pi t b iht ihb =>
    exact ⟨iht fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.1,
           ihb fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.2⟩
  | letE t v b iht ihv ihb =>
    exact ⟨iht fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.1.1,
           ihv fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.1.2,
           ihb fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.2⟩
  | proj hd _ s ihs =>
    cases hd with
    | name _ =>
      exact ihs fun k => by have := h k; simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at this; exact this.2
    | priv a => have := h a; simp [OpenTerm.mentions] at this

private theorem noPriv_apps_iff_cv : ∀ {f : OpenTerm} {xs : List OpenTerm},
    OpenTerm.NoPriv (f.apps xs) ↔
      OpenTerm.NoPriv f ∧ ∀ x ∈ xs, OpenTerm.NoPriv x
  | _, [] => by simp [OpenTermH.apps]
  | f, x :: xs => by
    constructor
    · intro h
      have ⟨hfx, hxs⟩ := (noPriv_apps_iff_cv (f := .app f x) (xs := xs)).mp h
      exact ⟨hfx.1, fun z hz => (List.mem_cons.mp hz).elim (fun hEq => hEq ▸ hfx.2) (hxs z)⟩
    · intro ⟨hf, hxs⟩
      exact (noPriv_apps_iff_cv (f := .app f x) (xs := xs)).mpr
        ⟨⟨hf, hxs x (List.mem_cons_self ..)⟩, fun z hz => hxs z (List.mem_cons_of_mem _ hz)⟩

private theorem noPriv_of_lvlMapEq_cv {x y : OpenTerm}
    (h : OpenTermH.LvlMapEq x y) (hx : OpenTerm.NoPriv x) : OpenTerm.NoPriv y := by
  induction h with
  | bound | free | sort _ | natLit | strLit => trivial
  | @const hd _ _ _ => cases hd <;> exact hx
  | app _ _ ih1 ih2 => exact ⟨ih1 hx.1, ih2 hx.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 hx.1, ih2 hx.2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1 hx.1, ih2 hx.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 hx.1, ih2 hx.2.1, ih3 hx.2.2⟩
  | @proj o _ _ _ _ ih =>
    cases o with
    | name _ => exact ih hx
    | priv _ => exact False.elim hx

private theorem noPriv_of_reads_P_cv {P : Pred} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} (hnone : ∀ a, P.ρ.coord (priv a) = none)
    {n m : Nat} {Ξ : LocalTele P.ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : OpenTerm} {e : Expr P.ζ ps.length n}
    (hr : Reads P.E .all P.ρ ps hnd Ξ φ (OpenTerm.close priv t) e) :
    OpenTerm.NoPriv t := by
  induction t generalizing n m Ξ φ e with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => trivial
  | const hd ls =>
    cases hd with
    | name _ => trivial
    | priv a =>
      cases hr with
      | const _ hhd =>
        simp [SessionHead.close, Roles.head, hnone a] at hhd
  | app f a ihf iha =>
    cases hr with
    | app hrf hra => exact ⟨ihf hrf, iha hra⟩
  | lam t b iht ihb =>
    cases hr with
    | lam hrt hrb => exact ⟨iht hrt, ihb hrb⟩
  | pi t b iht ihb =>
    cases hr with
    | pi hrt hrb => exact ⟨iht hrt, ihb hrb⟩
  | letE t v b iht ihv ihb =>
    cases hr with
    | letE hrt hrv hrb => exact ⟨iht hrt, ihv hrv, ihb hrb⟩
  | proj hd idx s ihs =>
    cases hd with
    | name _ =>
      cases hr
      next _ _ _ _ _ _ _ _ hrs => exact ihs hrs
    | priv a =>
      cases hr with
      | proj hcoord _ _ _ _ _ _ _ _ =>
        simp only [SessionHead.close] at hcoord
        rw [hnone a] at hcoord; cases hcoord

private theorem noPriv_to_no_priv_cv : ∀ {t : OpenTerm},
    OpenTerm.NoPriv t →
    (∀ a, OpenTerm.mentions [.priv a] t = false)
  | .bound _, _, _ => rfl
  | .free _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .natLit _, _, _ => rfl
  | .strLit _, _, _ => rfl
  | .const (.name _) _, _, _ => rfl
  | .const (.priv _) _, h, _ => False.elim h
  | .app f a, ⟨hf, ha⟩, k => by
    simp [OpenTerm.mentions, noPriv_to_no_priv_cv hf k, noPriv_to_no_priv_cv ha k]
  | .lam t b, ⟨ht, hb⟩, k => by
    simp [OpenTerm.mentions, noPriv_to_no_priv_cv ht k, noPriv_to_no_priv_cv hb k]
  | .pi t b, ⟨ht, hb⟩, k => by
    simp [OpenTerm.mentions, noPriv_to_no_priv_cv ht k, noPriv_to_no_priv_cv hb k]
  | .letE t v b, ⟨ht, hv, hb⟩, k => by
    simp [OpenTerm.mentions, noPriv_to_no_priv_cv ht k, noPriv_to_no_priv_cv hv k, noPriv_to_no_priv_cv hb k]
  | .proj (.name _) _ s, hs, k => by
    dsimp only [OpenTerm.NoPriv] at hs
    change ([SessionHead.priv k].contains (.name _) || OpenTerm.mentions [.priv k] s) = false
    rw [noPriv_to_no_priv_cv hs k]; rfl
  | .proj (.priv _) _ _, h, _ => False.elim h

private theorem forall₂_append_cv2 {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h h1, h2 => .cons h (forall₂_append_cv2 h1 h2)

private theorem sizeOf_apps_gt_mem_cv :
    ∀ (f : OpenTerm) (xs : List OpenTerm) (x : OpenTerm),
      x ∈ xs → sizeOf x < sizeOf (f.apps xs)
  | _, [], _, h => nomatch h
  | f, a :: rest, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · have hle : ∀ (g : OpenTerm) (ys : List OpenTerm), sizeOf g ≤ sizeOf (g.apps ys) := by
        intro g ys; induction ys generalizing g with
        | nil => exact Nat.le_refl _
        | cons y ys ih =>
          have h1 : sizeOf g < sizeOf (OpenTermH.app g y) := by simp; omega
          exact Nat.le_trans (Nat.le_of_lt h1) (ih (OpenTermH.app g y))
      have h1 : sizeOf x < sizeOf (OpenTermH.app f x) := by simp
      exact Nat.lt_of_lt_of_le h1 (hle (.app f x) rest)
    · exact sizeOf_apps_gt_mem_cv (.app f a) rest x h'

/-- On any term without `.priv`, `SpecOrigin` implies `OpenTermH.LvlMapEq (specOpen ...)`. -/
private theorem specOrigin_noPriv_lvlMapEq_specOpen
    {N kLevels : List Name} (hndK : kLevels.Nodup)
    {us : List ULevel} (husLen : us.length = kLevels.length)
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm} (hP_len : P_K.length = ps.length)
    (hθ_P : ∀ q : Fin P_K.length, θ P_K[q] = some (ps[q.val]'(by omega)))
    {nK : Nat} {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {x x' : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hnp : OpenTerm.NoPriv x) :
    OpenTermH.LvlMapEq (specOpen kLevels us θ fl x) x' := by
  match h with
  | .occ (n := n) (rest := rest) (rest' := rest') _ hrest =>
    rw [specOpen_apps]
    have hconst : OpenTermH.LvlMapEq (specOpen kLevels us θ fl (.const (.name n) (kLevels.map .param)))
        (.const (.name n) us) := by
      simp only [specOpen]
      apply OpenTermH.LvlMapEq.const
      rw [List.forall₂_iff_get]
      refine ⟨by simp [husLen], fun i h1 h2 => ?_⟩
      simp only [List.length_map] at h1
      simp only [List.get_eq_getElem, List.getElem_map, ULevel.subst]
      have hidx : kLevels.idxOf? kLevels[i] = some i := list_idxOf?_eq_of_nodup_getElem_cv hndK h1
      rw [hidx]; dsimp only
      rw [List.getElem?_eq_getElem h2, Option.getD_some]
      intro _; rfl
    have hP_eq : (P_K.map OpenTermH.free).map (specOpen kLevels us θ fl) = ps := by
      apply List.ext_getElem (by simp [hP_len])
      intro i h1 h2
      simp only [List.getElem_map, specOpen]
      have hi : i < P_K.length := by simp at h1; exact h1
      have hθi : θ P_K[i] = some (ps[i]'(by omega)) := by
        simpa only [Fin.getElem_fin] using hθ_P ⟨i, hi⟩
      rw [hθi]
    have hrest_np : ∀ r ∈ rest, OpenTerm.NoPriv r := by
      have ⟨_, hall⟩ := noPriv_apps_iff_cv.mp hnp
      exact fun r hr => hall r (List.mem_append_right _ hr)
    have hrest_lvl : List.Forall₂ OpenTermH.LvlMapEq (rest.map (specOpen kLevels us θ fl)) rest' := by
      have hgo : ∀ {rs rs' : List OpenTerm},
          List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rs rs' →
          (∀ r ∈ rs, sizeOf r < sizeOf ((OpenTermH.const (.name n) (kLevels.map .param)).apps (P_K.map .free ++ rest))) →
          (∀ r ∈ rs, OpenTerm.NoPriv r) →
          List.Forall₂ OpenTermH.LvlMapEq (rs.map (specOpen kLevels us θ fl)) rs' := by
        intro rs rs' hfr hsz hnr
        induction hfr with
        | nil => exact .nil
        | @cons r r' rs1 rs1' hr _ ihr =>
          have _ : sizeOf r < sizeOf ((OpenTermH.const (.name n) (kLevels.map .param)).apps (P_K.map .free ++ rest)) :=
            hsz r (List.mem_cons_self ..)
          exact .cons
            (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P hr (hnr r (List.mem_cons_self ..)))
            (ihr (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) (fun z hz => hnr z (List.mem_cons_of_mem _ hz)))
      exact hgo hrest (fun r hr => sizeOf_apps_gt_mem_cv _ _ r (List.mem_append_right _ hr)) hrest_np
    have hargs : List.Forall₂ OpenTermH.LvlMapEq
        ((P_K.map OpenTermH.free ++ rest).map (specOpen kLevels us θ fl)) (ps ++ rest') := by
      rw [List.map_append, hP_eq]
      exact forall₂_append_cv2
        (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => openTermH_lvlMapEq_refl _⟩)
        hrest_lvl
    exact openTermH_lvlMapEq_apps hconst hargs
  | .priv _ =>
    have ⟨hhead, _⟩ := noPriv_apps_iff_cv.mp hnp
    exact False.elim hhead
  | .param hθx =>
    simp only [specOpen, hθx]
    exact openTermH_lvlMapEq_refl _
  | .free hθx =>
    simp only [specOpen, hθx]
    exact .free
  | .bound => exact .bound
  | .sort hl => exact .sort hl
  | .const _ _ hls =>
    exact .const (List.forall₂_map_left_iff.mpr hls)
  | .app h1 h2 =>
    exact .app (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h1 hnp.1)
      (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h2 hnp.2)
  | .lam h1 h2 =>
    exact .lam (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h1 hnp.1)
      (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h2 hnp.2)
  | .pi h1 h2 =>
    exact .pi (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h1 hnp.1)
      (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h2 hnp.2)
  | .letE h1 h2 h3 =>
    exact .letE (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h1 hnp.1)
      (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h2 hnp.2.1)
      (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h3 hnp.2.2)
  | .proj (o := o) h1 =>
    cases o with
    | name _ => exact .proj (specOrigin_noPriv_lvlMapEq_specOpen hndK husLen hP_len hθ_P h1 hnp)
    | priv _ => exact False.elim hnp
  | .natLit => exact .natLit
  | .strLit => exact .strLit
termination_by sizeOf x

private theorem openTerm_apps_spine_cv {Hd : Type} :
    ∀ (g : OpenTermH Hd) (ys : List (OpenTermH Hd)),
      (g.apps ys).spine = (g.spine.1, g.spine.2 ++ ys)
  | _, [] => by simp [OpenTermH.apps]
  | g, y :: ys => by
    change ((OpenTermH.app g y).apps ys).spine = _
    rw [openTerm_apps_spine_cv (.app g y) ys]
    simp [OpenTermH.spine, List.append_assoc]

/-- Spine head inversion of `SpecOrigin` for a non-`N`, non-`.priv` constant. -/
private theorem specOrigin_head_other
    {N kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm}
    {nK : Nat} {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {x x' : OpenTerm} {n : Name} {ls : List ULevel} {args : List OpenTerm}
    (hn : n ∉ N)
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.const (.name n) ls, args)) :
    ∃ ls' args', x'.spine = (.const (.name n) ls', args') ∧
      List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ls ls' ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) args args' := by
  match h with
  | .occ (n := n₀) hn₀ _ =>
    rw [openTerm_apps_spine_cv] at hsp
    simp only [OpenTermH.spine, Prod.mk.injEq] at hsp
    have hEq := hsp.1
    cases hEq
    exact absurd hn₀ hn
  | .priv _ =>
    rw [openTerm_apps_spine_cv] at hsp
    simp [OpenTermH.spine] at hsp
  | .param _ | .free _ | .bound | .sort _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ | .natLit | .strLit =>
    simp [OpenTermH.spine] at hsp
  | .const _ _ hls =>
    simp only [OpenTermH.spine, Prod.mk.injEq] at hsp
    obtain ⟨h1, rfl⟩ := hsp
    cases h1
    exact ⟨_, [], rfl, hls, .nil⟩
  | .app (f := f) (a' := a') hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hsf : f.spine with
    | mk hd fargs =>
      rw [hsf] at hsp
      simp only [Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      obtain ⟨ls', fargs', hsf', hls', hfa'⟩ := specOrigin_head_other hn hf hsf
      refine ⟨ls', fargs' ++ [a'], ?_, hls', forall₂_append_cv2 hfa' (.cons ha .nil)⟩
      simp [OpenTermH.spine, hsf']

/-- Forward one-step gadget strip along `SpecOrigin`. -/
private theorem specOrigin_gadgetArg_fwd
    {N kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm}
    {nK : Nat} {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {unary binary : List Name} (huN : ∀ n ∈ unary, n ∉ N) (hbN : ∀ n ∈ binary, n ∉ N)
    {x x' y : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hga : OpenTerm.gadgetArg unary binary x = some y) :
    ∃ y', OpenTerm.gadgetArg unary binary x' = some y' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs y y' := by
  unfold OpenTerm.gadgetArg at hga
  split at hga
  · rename_i n l a hsp
    split at hga
    · rename_i hcont
      cases hga
      have hn : n ∉ N := huN n (List.contains_iff_mem.mp hcont)
      obtain ⟨ls', args', hsp', hls', hargs'⟩ := specOrigin_head_other hn h hsp
      cases hls' with
      | cons _ hls_nil =>
        cases hls_nil with
        | nil =>
          cases hargs' with
          | cons ha hargs_nil =>
            cases hargs_nil with
            | nil =>
              refine ⟨_, ?_, ha⟩
              unfold OpenTerm.gadgetArg
              rw [hsp']; dsimp only; rw [ite_eq_left hcont]
    · cases hga
  · rename_i n l a b hsp
    split at hga
    · rename_i hcont
      cases hga
      have hn : n ∉ N := hbN n (List.contains_iff_mem.mp hcont)
      obtain ⟨ls', args', hsp', hls', hargs'⟩ := specOrigin_head_other hn h hsp
      cases hls' with
      | cons _ hls_nil =>
        cases hls_nil with
        | nil =>
          cases hargs' with
          | cons ha hargs_rest =>
            cases hargs_rest with
            | cons _ hargs_nil =>
              cases hargs_nil with
              | nil =>
                refine ⟨_, ?_, ha⟩
                unfold OpenTerm.gadgetArg
                rw [hsp']; dsimp only; rw [ite_eq_left hcont]
    · cases hga
  · cases hga

private theorem gadgetArg_levelsIn_cv {unary binary ps : List Name} {priv : Nat → Name}
    {x y : OpenTerm} (hga : OpenTerm.gadgetArg unary binary x = some y)
    (hx : Term.LevelsIn ps (OpenTerm.close priv x)) :
    Term.LevelsIn ps (OpenTerm.close priv y) := by
  have hsp := (openTerm_levelsIn_spine_cv hx).2
  have hmem : y ∈ x.spine.2 := by
    unfold OpenTerm.gadgetArg at hga
    split at hga
    · rename_i heq; rw [heq]; split at hga <;> simp_all
    · rename_i heq; rw [heq]; split at hga <;> simp_all
    · cases hga
  exact hsp y hmem

/-- Forward `UnannotatesT` along `SpecOrigin`: produces an intermediate `mid` (`SpecOrigin y mid`)
and a fully unannotated `y'` (`UnannotatesT unary binary mid y'` and `UnannotatesT unary binary x' y'`). -/
private theorem specOrigin_unannotates_fwd
    {N kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm}
    {nK : Nat} {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {unary binary : List Name} (huN : ∀ n ∈ unary, n ∉ N) (hbN : ∀ n ∈ binary, n ∉ N)
    {x x' y : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hu : UnannotatesT unary binary x y) :
    ∃ mid y', SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs y mid ∧
      UnannotatesT unary binary mid y' ∧ UnannotatesT unary binary x' y' ∧
      (∀ {lps : List Name} {priv : Nat → Name},
        Term.LevelsIn lps (OpenTerm.close priv x') → Term.LevelsIn lps (OpenTerm.close priv mid)) := by
  induction hu generalizing x' with
  | done _ =>
    obtain ⟨y', huy'⟩ := unannotatesT_total unary binary x'
    exact ⟨x', y', h, huy', huy', fun hx' => hx'⟩
  | strip hga _ ih =>
    obtain ⟨x₁', hga', h1⟩ := specOrigin_gadgetArg_fwd huN hbN h hga
    obtain ⟨mid, y', hmid, hum, hux₁, hlvl⟩ := ih h1
    exact ⟨mid, y', hmid, hum, .strip hga' hux₁, fun hx' => hlvl (gadgetArg_levelsIn_cv hga' hx')⟩

private def Term.NoConstInCV (N : List Name) : Term → Prop
  | .const nm _ => nm ∉ N
  | .app f a => f.NoConstInCV N ∧ a.NoConstInCV N
  | .lam t b | .pi t b => t.NoConstInCV N ∧ b.NoConstInCV N
  | .letE t v b => t.NoConstInCV N ∧ v.NoConstInCV N ∧ b.NoConstInCV N
  | .proj _ _ s => s.NoConstInCV N
  | _ => True

private theorem ulevel_subst_eval_congr_cv2 {rParams kLevels : List Name} {us ws ws' : List ULevel}
    (hlen : ws.length = rParams.length)
    (hws : List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ws ws')
    {l : ULevel} (hl : l.ParamsIn rParams) (φ : Name → Nat) :
    ((l.subst rParams ws).subst kLevels us).eval φ = (l.subst rParams ws').eval φ := by
  induction l with
  | zero => rfl
  | succ a ih => exact congrArg (· + 1) (ih hl)
  | max a b iha ihb => exact congrArg₂ Nat.max (iha hl.1) (ihb hl.2)
  | imax a b iha ihb =>
    simp only [ULevel.subst, ULevel.eval]
    rw [iha hl.1, ihb hl.2]
  | param nm =>
    simp only [ULevel.subst]
    cases hidx : rParams.idxOf? nm with
    | none => exact absurd hl (List.idxOf?_eq_none_iff.mp hidx)
    | some i =>
      have hi : i < rParams.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hi1 : i < ws.length := by omega
      have hi2 : i < ws'.length := by have := hws.length_eq; omega
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some]
      exact (List.forall₂_iff_get.mp hws).2 i hi1 hi2 φ

private theorem specOrigin_term_substLevels_noConst_cv
    {N kLevels : List Name} {us : List ULevel} {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm} {nK : Nat}
    {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {rParams : List Name} {ws ws' : List ULevel}
    (hlen : ws.length = rParams.length)
    (hws : List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ws ws')
    (v : Term) (hlvl : Term.LevelsIn rParams v)
    (hnoF : ∀ z, v.toOpen.freeIn z = false)
    (hnoN : v.NoConstInCV N) :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
      (v.toOpen.substLevels rParams ws) (v.toOpen.substLevels rParams ws') := by
  induction v with
  | bound i => exact .bound
  | free z =>
    have h := hnoF z; simp [Term.toOpen, OpenTermH.freeIn] at h
  | sort l => exact .sort (ulevel_subst_eval_congr_cv2 hlen hws hlvl)
  | const nm ls =>
    refine .const (fun n₀ hn₀ heq => by injection heq with hnm; exact hnoN (hnm ▸ hn₀))
      (fun _ hc => by cases hc) ?_
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 φ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ulevel_subst_eval_congr_cv2 hlen hws (hlvl _ (List.getElem_mem (by simp at h1; exact h1))) φ
  | natLit k => exact .natLit
  | strLit s => exact .strLit
  | app f a ihf iha =>
    exact .app (ihf hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).1) hnoN.1)
      (iha hlvl.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hnoN.2)
  | lam t b iht ihb =>
    exact .lam (iht hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).1) hnoN.1)
      (ihb hlvl.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hnoN.2)
  | pi t b iht ihb =>
    exact .pi (iht hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).1) hnoN.1)
      (ihb hlvl.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hnoN.2)
  | letE t v b iht ihv ihb =>
    exact .letE
      (iht hlvl.1 (fun z => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hnoF z)).1).1) hnoN.1)
      (ihv hlvl.2.1 (fun z => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hnoF z)).1).2) hnoN.2.1)
      (ihb hlvl.2.2 (fun z => (Bool.or_eq_false_iff.mp (hnoF z)).2) hnoN.2.2)
  | proj o i s ihs => exact .proj (ihs hlvl hnoF hnoN)

private theorem specOrigin_spine_lam_cv
    {N kLevels : List Name} {us : List ULevel} {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm} {nK : Nat}
    {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {x x' A b : OpenTerm} {args : List OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.lam A b, args)) :
    ∃ A' b' args', x'.spine = (.lam A' b', args') ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs A A' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) args args' := by
  match h with
  | .occ _ _ | .priv _ =>
    rw [openTerm_apps_spine_cv] at hsp; simp [OpenTermH.spine] at hsp
  | .lam ht hb =>
    simp only [OpenTermH.spine, Prod.mk.injEq] at hsp
    obtain ⟨h1, rfl⟩ := hsp; cases h1
    exact ⟨_, _, [], rfl, ht, hb, .nil⟩
  | .app (f := f) (a' := a') hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hsf : f.spine with
    | mk hd fargs =>
      rw [hsf] at hsp; simp only [Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      obtain ⟨A', b', fargs', hsf', hA, hb, hfa⟩ := specOrigin_spine_lam_cv hf hsf
      exact ⟨A', b', fargs' ++ [a'], by simp [OpenTermH.spine, hsf'], hA, hb, forall₂_append_cv2 hfa (.cons ha .nil)⟩
  | .param _ | .free _ | .bound | .sort _ | .const _ _ _ | .natLit | .strLit | .pi _ _ | .letE _ _ _ | .proj _ =>
    simp [OpenTermH.spine] at hsp
termination_by sizeOf x

private theorem specOrigin_spine_letE_cv
    {N kLevels : List Name} {us : List ULevel} {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm} {nK : Nat}
    {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {x x' A v b : OpenTerm} {args : List OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.letE A v b, args)) :
    ∃ A' v' b' args', x'.spine = (.letE A' v' b', args') ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs A A' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs v v' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) args args' := by
  match h with
  | .occ _ _ | .priv _ =>
    rw [openTerm_apps_spine_cv] at hsp; simp [OpenTermH.spine] at hsp
  | .letE ht hv hb =>
    simp only [OpenTermH.spine, Prod.mk.injEq] at hsp
    obtain ⟨h1, rfl⟩ := hsp; cases h1
    exact ⟨_, _, _, [], rfl, ht, hv, hb, .nil⟩
  | .app (f := f) (a' := a') hf ha =>
    simp only [OpenTermH.spine] at hsp
    cases hsf : f.spine with
    | mk hd fargs =>
      rw [hsf] at hsp; simp only [Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      obtain ⟨A', v', b', fargs', hsf', hA, hv, hb, hfa⟩ := specOrigin_spine_letE_cv hf hsf
      exact ⟨A', v', b', fargs' ++ [a'], by simp [OpenTermH.spine, hsf'], hA, hv, hb,
        forall₂_append_cv2 hfa (.cons ha .nil)⟩
  | .param _ | .free _ | .bound | .sort _ | .const _ _ _ | .natLit | .strLit | .lam _ _ | .pi _ _ | .proj _ =>
    simp [OpenTermH.spine] at hsp
termination_by sizeOf x

private theorem specOrigin_step_noConst_cv
    {N kLevels : List Name} {us : List ULevel} {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm} {nK : Nat}
    {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {rows₀ : List Row}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.name ∉ N ∧ r.params.Nodup ∧ Term.LevelsIn r.params v ∧
      (∀ z, v.toOpen.freeIn z = false) ∧ v.NoConstInCV N)
    {x x' y : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hstep : ExposeStepCanon rows₀ x y) :
    ∃ y', ExposeStepCanon rows₀ x' y' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs y y' := by
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨nm, ws, rest, r, v, hints, hsp, hr, hnm, hk, hu, hp, hlen, rfl⟩
  · obtain ⟨A', b', args', hsp', _, hb, hargs⟩ := specOrigin_spine_lam_cv h hsp
    cases hargs with
    | cons hv hrest =>
      rename_i v' rest'
      exact ⟨(b'.substOne v' 0).apps rest', Or.inl ⟨A', b', v', rest', hsp', rfl⟩,
        SpecOrigin.apps (SpecOrigin.substOne hθ hps hhitPs 0 hb hv) hrest⟩
  · obtain ⟨A', v', b', args', hsp', _, hv, hb, hrest⟩ := specOrigin_spine_letE_cv h hsp
    exact ⟨(b'.substOne v' 0).apps args', Or.inr (Or.inl ⟨A', v', b', args', hsp', rfl⟩),
      SpecOrigin.apps (SpecOrigin.substOne hθ hps hhitPs 0 hb hv) hrest⟩
  · obtain ⟨hnotN, _, hlvl, hnoF, hnoN⟩ := hrows r hr v hints hk hu hp
    rw [hnm] at hnotN
    obtain ⟨ws', rest', hsp', hws, hrest⟩ := specOrigin_head_other hnotN h hsp
    have hlen' : ws'.length = r.params.length := by have := hws.length_eq; omega
    refine ⟨(v.toOpen.substLevels r.params ws').apps rest',
      Or.inr (Or.inr ⟨nm, ws', rest', r, v, hints, hsp', hr, hnm, hk, hu, hp, hlen', rfl⟩),
      SpecOrigin.apps (specOrigin_term_substLevels_noConst_cv hlen hws v hlvl hnoF hnoN) hrest⟩

/-- Forward `CanonWalk` transport along `SpecOrigin`! -/
private theorem canonWalk_specOrigin_fwd
    {rows₀ : List Row} {N kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {P_K : List Nat} {ps : List OpenTerm}
    {nK : Nat} {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}
    {unary binary : List Name}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.name ∉ N ∧ r.params.Nodup ∧ Term.LevelsIn r.params v ∧
      (∀ z, v.toOpen.freeIn z = false) ∧ v.NoConstInCV N)
    (huN : ∀ n ∈ unary, n ∉ N) (hbN : ∀ n ∈ binary, n ∉ N)
    {x x' : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hw : CanonWalk rows₀ unary binary x bs z)
    (hnone : ∀ p ∈ bs, θ p.1 = none)
    {lps : List Name} {priv : Nat → Name}
    (hlvl : Term.LevelsIn lps (OpenTerm.close priv x')) :
    ∃ bs' z', CanonWalk rows₀ unary binary x' bs' z' ∧
      List.Forall₂ (fun p q => q.1 = fl p.1 ∧
        ∃ mid, SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs p.2 mid ∧
          UnannotatesT unary binary mid q.2 ∧
          Term.LevelsIn lps (OpenTerm.close priv mid)) bs bs' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs z z' ∧
      Term.LevelsIn lps (OpenTerm.close priv z') := by
  induction hw generalizing x' with
  | done => exact ⟨[], x', .done, .nil, h, hlvl⟩
  | expose hstep _ ih =>
    obtain ⟨y', hstep', hy⟩ := specOrigin_step_noConst_cv hθ hps hhitPs hrows h hstep
    have hylvl := exposeStepCanon_levelsIn_cv (fun r hr v hints hk hu hp => (hrows r hr v hints hk hu hp).2.2.1) hstep' hlvl
    obtain ⟨bs', z', hw', hbs', hz', hzlvl⟩ := ih hy hnone hylvl
    exact ⟨bs', z', .expose hstep' hw', hbs', hz', hzlvl⟩
  | @peel A A' B i bs z hu _ ih =>
    have hi : θ i = none := hnone (i, A') (List.mem_cons_self ..)
    have hnone' : ∀ p ∈ bs, θ p.1 = none := fun p hp => hnone p (List.mem_cons_of_mem _ hp)
    obtain ⟨A_s, B_s, rfl, hA, hB⟩ := SpecOrigin.peel hθ hps hhitPs hi h
    obtain ⟨mid, A_s', hmid, huMid, huAs, hmidLvl⟩ := specOrigin_unannotates_fwd huN hbN hA hu
    have hB_lvl : Term.LevelsIn lps (OpenTerm.close priv (B_s.substOne (.free (fl i)) 0)) :=
      openTerm_levelsIn_substOne_cv (v := .free (fl i)) trivial 0 hlvl.2
    obtain ⟨bs', z', hw', hbs', hz', hzlvl⟩ := ih hB hnone' hB_lvl
    exact ⟨(fl i, A_s') :: bs', z', .peel huAs hw',
      .cons ⟨rfl, mid, hmid, huMid, hmidLvl hlvl.1⟩ hbs', hz', hzlvl⟩

/-! ### 1.2 `MatchedBinder` → `CtxEquiv` in `defAuxEnv` -/

private theorem ctx_wf_take_cv {ζ : Sigs} {E : Env ζ} {ℓ a m : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + m)} (h : E[Γ ++ Δ] ⊢ ok)
    (k : Nat) (hk : k ≤ m) :
    E[Γ ++ Δ.take k hk] ⊢ ok := by
  have hgo : ∀ (d k : Nat) (hd : k + d = m), E[Γ ++ Δ.take k (by omega)] ⊢ ok := by
    intro d; induction d with
    | zero =>
      intro k hd
      have hkm : k = m := by omega
      subst hkm; simpa [Ctx.take_full] using h
    | succ d' ih =>
      intro k hd
      have hsucc : E[Γ ++ Δ.take (k + 1) (by omega)] ⊢ ok := ih (k + 1) (by omega)
      rw [Ctx.take_succ] at hsucc
      cases hsucc with
      | snoc h' _ => exact h'
  exact hgo (m - k) k (by omega)

private theorem ctx_wf_proj_ty_cv {ζ : Sigs} {E : Env ζ} {ℓ a m : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a (a + m)} (h : E[Γ ++ Δ] ⊢ ok)
    (j : Fin m) :
    ∃ u, E[Γ ++ Δ.take j.val (Nat.le_of_lt j.isLt)] ⊢ Δ.proj j : .sort u := by
  have h1 := ctx_wf_take_cv h (j.val + 1) j.isLt
  rw [Ctx.take_succ] at h1
  cases h1 with
  | snoc _ hty => exact hty

private theorem paramWF_wk_tele_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {n m : Nat} (hnp : bev.fe.np ≤ n)
    {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n}
    (hparam : (defAuxEnv P b syn bev)[Γ] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt hnp⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    (Δ : Ctx (defAuxSigs P b syn) syn.universes.length n (n + m))
    (hΓΔ : (defAuxEnv P b syn bev)[Γ ++ Δ] ⊢ ok) :
    (defAuxEnv P b syn bev)[Γ ++ Δ] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs := by
  induction Δ using Tele.addInduction with
  | nil => exact hparam
  | snoc m' Δ' A ih =>
    cases hΓΔ with
    | snoc hΓ' _ =>
      have hsub := ih hΓ'
      intro q
      have hq := (hsub q).wk A
      have hqlt : q.val < n + m' := by omega
      have hvarEq : (Expr.var ⟨q.val, by omega⟩ :
          Expr (defAuxSigs P b syn) syn.universes.length (n + m')).wk =
          Expr.var ⟨q.val, by omega⟩ := by
        simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, hqlt]
      rw [hvarEq] at hq
      have htyEq : (Expr.subst (n := n + m')
          (fun q' : Fin bev.fe.np => .var ⟨q'.val, by omega⟩)
          (((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs).get q)).wk =
          Expr.subst (n := n + m' + 1)
          (fun q' : Fin bev.fe.np => .var ⟨q'.val, by omega⟩)
          (((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs).get q) := by
        rw [← Expr.subst_wk, Expr.subst_subst]; congr 1
      rwa [htyEq] at hq

private theorem reg_closed_and_former_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) :
    (∀ a : Fin syn.registry.length, ∀ p ∈ (syn.registry[a]).key.abstractedParams,
      (dexprOpenAt syn.P p).ClosedAt 0 ∧ ScopedT (syn.P.map Prod.fst) (dexprOpenAt syn.P p)) ∧
    (∀ a : Fin syn.registry.length, ∃ r ∈ P.rows, r.name = (syn.registry[a]).key.containerOcc ∧
      r.kind.isFormer = true) := by
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun a p hp => ?_, fun a => ?_⟩
  · have hcl : (dexprToOpen p).ClosedAt syn.P.length := by
      obtain ⟨_, _, hargsLen, hargsRd⟩ := bev.reads.2.2.2.2.2.1 a
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hp
      have hq' : q < (bev.entry a).J.nparams := by simp only [List.length_map] at hargsLen; omega
      have hrd := (hargsRd ⟨q, hq'⟩).1
      have hcl_t : (OpenTerm.close bev.priv (OpenTerm.ofDExpr ((syn.registry[a]).key.abstractedParams[q]'hq))).ClosedAt
          bev.fe.np := by
        simpa [List.getElem_map] using reads_closedAt hrd
      have hnp : bev.fe.np = syn.P.length := by
        have := bev.np_eq; omega
      rw [← hnp]
      have hcl_of_close : ∀ (t : OpenTerm) (d : Nat), (OpenTerm.close bev.priv t).ClosedAt d → t.ClosedAt d := by
        intro t; induction t with
        | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ h; exact h
        | app _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 d h1, ih2 d h2⟩
        | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 d h1, ih2 (d + 1) h2⟩
        | letE _ _ _ ih1 ih2 ih3 => intro d ⟨h1, h2, h3⟩; exact ⟨ih1 d h1, ih2 d h2, ih3 (d + 1) h3⟩
        | proj _ _ _ ih => intro d h; exact ih d h
      exact hcl_of_close _ _ hcl_t
    have hgo : ∀ (t : OpenTerm) (d : Nat), t.ClosedAt (d + syn.P.length) →
        (∀ z, t.freeIn z = false) →
        (t.mapVars (fun d' i =>
          if h : 0 + d' ≤ i ∧ i - (0 + d') < (syn.P.map Prod.fst).length then
            .free ((syn.P.map Prod.fst)[(syn.P.map Prod.fst).length - 1 - (i - (0 + d'))]'(by omega))
          else .bound i) (fun _ x => .free x) d).ClosedAt d ∧
        ScopedT (syn.P.map Prod.fst) (t.mapVars (fun d' i =>
          if h : 0 + d' ≤ i ∧ i - (0 + d') < (syn.P.map Prod.fst).length then
            .free ((syn.P.map Prod.fst)[(syn.P.map Prod.fst).length - 1 - (i - (0 + d'))]'(by omega))
          else .bound i) (fun _ x => .free x) d) := by
      intro t; induction t with
      | bound i =>
        intro d hlt _
        dsimp [OpenTermH.ClosedAt] at hlt
        simp only [OpenTermH.mapVars]
        by_cases hc : 0 + d ≤ i ∧ i - (0 + d) < (syn.P.map Prod.fst).length
        · rw [dite_eq_left hc]
          exact ⟨trivial, List.getElem_mem _⟩
        · rw [dite_eq_right hc]
          simp only [List.length_map] at hc
          exact ⟨by dsimp [OpenTermH.ClosedAt]; omega, trivial⟩
      | free x =>
        intro _ _ hnf; have := hnf x; simp [OpenTermH.freeIn] at this
      | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ _; exact ⟨trivial, trivial⟩
      | app f a ihf iha =>
        intro d ⟨h1, h2⟩ hnf
        have hnf1 : ∀ z, f.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.1
        have hnf2 : ∀ z, a.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.2
        exact ⟨⟨(ihf d h1 hnf1).1, (iha d h2 hnf2).1⟩, ⟨(ihf d h1 hnf1).2, (iha d h2 hnf2).2⟩⟩
      | lam t b iht ihb =>
        intro d ⟨h1, h2⟩ hnf
        have hnf1 : ∀ z, t.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.1
        have hnf2 : ∀ z, b.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.2
        have h2' : b.ClosedAt ((d + 1) + syn.P.length) := by
          have heq : d + syn.P.length + 1 = d + 1 + syn.P.length := by omega
          exact heq ▸ h2
        exact ⟨⟨(iht d h1 hnf1).1, (ihb (d + 1) h2' hnf2).1⟩, ⟨(iht d h1 hnf1).2, (ihb (d + 1) h2' hnf2).2⟩⟩
      | pi t b iht ihb =>
        intro d ⟨h1, h2⟩ hnf
        have hnf1 : ∀ z, t.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.1
        have hnf2 : ∀ z, b.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.2
        have h2' : b.ClosedAt ((d + 1) + syn.P.length) := by
          have heq : d + syn.P.length + 1 = d + 1 + syn.P.length := by omega
          exact heq ▸ h2
        exact ⟨⟨(iht d h1 hnf1).1, (ihb (d + 1) h2' hnf2).1⟩, ⟨(iht d h1 hnf1).2, (ihb (d + 1) h2' hnf2).2⟩⟩
      | letE t v b iht ihv ihb =>
        intro d ⟨h1, h2, h3⟩ hnf
        have hnf1 : ∀ z, t.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.1.1
        have hnf2 : ∀ z, v.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.1.2
        have hnf3 : ∀ z, b.freeIn z = false := fun z => by
          have := hnf z; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at this; exact this.2
        have h3' : b.ClosedAt ((d + 1) + syn.P.length) := by
          have heq : d + syn.P.length + 1 = d + 1 + syn.P.length := by omega
          exact heq ▸ h3
        exact ⟨⟨(iht d h1 hnf1).1, (ihv d h2 hnf2).1, (ihb (d + 1) h3' hnf3).1⟩,
               ⟨(iht d h1 hnf1).2, (ihv d h2 hnf2).2, (ihb (d + 1) h3' hnf3).2⟩⟩
      | proj _ _ s ihs => intro d h1 hnf; exact ihs d h1 hnf
    have hnoFree : ∀ (d : DExpr SessionHead) (z : Nat), (dexprToOpen d).freeIn z = false := by
      intro d; induction d with
      | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
      | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
        intro z; simp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.freeIn, ih1 z, ih2 z]
      | letE _ _ _ ih1 ih2 ih3 =>
        intro z; simp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.freeIn, ih1 z, ih2 z, ih3 z]
      | proj _ _ _ ih => intro z; exact ih z
    exact hgo (dexprToOpen p) 0 (by simpa using hcl) (hnoFree p)
  · obtain ⟨r, hr, hnm, _, _, _, _, _, _, _, _, _, hkind, _⟩ :=
      hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a
    exact ⟨r, hr, hnm, by rw [hkind]; rfl⟩

private theorem closedAt_apps_iff_cv {d : Nat} : ∀ {f : OpenTerm} {xs : List OpenTerm},
    (f.apps xs).ClosedAt d ↔ f.ClosedAt d ∧ ∀ x ∈ xs, x.ClosedAt d
  | _, [] => by simp [OpenTermH.apps]
  | f, x :: xs => by
    constructor
    · intro h
      have ⟨hfx, hxs⟩ := (closedAt_apps_iff_cv (d := d) (f := .app f x) (xs := xs)).mp h
      exact ⟨hfx.1, fun z hz => (List.mem_cons.mp hz).elim (fun hEq => hEq ▸ hfx.2) (hxs z)⟩
    · intro ⟨hf, hxs⟩
      exact (closedAt_apps_iff_cv (d := d) (f := .app f x) (xs := xs)).mpr
        ⟨⟨hf, hxs x (List.mem_cons_self ..)⟩, fun z hz => hxs z (List.mem_cons_of_mem _ hz)⟩

private theorem partialRepl_closedAt_cv {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    {s b : OpenTerm} {d : Nat} (h : PartialRepl P lsB reg s b) (hc : s.ClosedAt d) :
    b.ClosedAt d := by
  match h with
  | .bound => exact hc
  | .free | .sort | .const | .natLit | .strLit => trivial
  | .app h1 h2 => exact ⟨partialRepl_closedAt_cv h1 hc.1, partialRepl_closedAt_cv h2 hc.2⟩
  | .lam h1 h2 => exact ⟨partialRepl_closedAt_cv h1 hc.1, partialRepl_closedAt_cv h2 hc.2⟩
  | .pi h1 h2 => exact ⟨partialRepl_closedAt_cv h1 hc.1, partialRepl_closedAt_cv h2 hc.2⟩
  | .letE h1 h2 h3 =>
    exact ⟨partialRepl_closedAt_cv h1 hc.1, partialRepl_closedAt_cv h2 hc.2.1, partialRepl_closedAt_cv h3 hc.2.2⟩
  | .proj (s := s₀) (s' := s₀') h1 => exact partialRepl_closedAt_cv (s := s₀) (b := s₀') (d := d) h1 hc
  | .hit (a := a) (rest_s := rest_s) (rest_b := rest_b) hrest =>
    rw [closedAt_apps_iff_cv] at hc ⊢
    refine ⟨trivial, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hyP | hyR
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hyP; trivial
    · have hgo : ∀ {rs rb : List OpenTerm},
          List.Forall₂ (PartialRepl P lsB reg) rs rb →
          (∀ x ∈ rs, sizeOf x < sizeOf ((OpenTermH.const (.name reg[a].key.containerOcc)
            (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
            (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s))) →
          (∀ x ∈ rs, x.ClosedAt d) →
          ∀ y ∈ rb, y.ClosedAt d := by
        intro rs rb hfr hsz hcs
        induction hfr with
        | nil => intro _ hm; cases hm
        | @cons x₁ y₁ xs₁ ys₁ hxy _ ih =>
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · have _ := hsz x₁ (List.mem_cons_self ..)
            exact partialRepl_closedAt_cv hxy (hcs x₁ (List.mem_cons_self ..))
          · exact ih (fun w hw => hsz w (List.mem_cons_of_mem _ hw))
              (fun w hw => hcs w (List.mem_cons_of_mem _ hw)) z hz'
      exact hgo hrest
        (fun x hx => sizeOf_apps_gt_mem_cv _ _ x (List.mem_append_right _ hx))
        (fun x hx => hc.2 x (List.mem_append_right _ hx))
        y hyR
termination_by sizeOf s

/-- `MatchedBinder` telescope equivalence in `defAuxEnv` using `partialRepl_two_unannotates`,
`PartialRepl.reads_exists`, and `reads_unannotates`. -/
private theorem matchedBinders_defAux_equiv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    {uK bK : List Name} (hgK : GadgetsOK P.rows uK bK)
    {n : Nat} (hnp : bev.fe.np ≤ n)
    {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n}
    (hΓ : (defAuxEnv P b syn bev)[Γ] ⊢ ok)
    (hparam : (defAuxEnv P b syn bev)[Γ] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt hnp⟩) ⊣
      (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)
    {xs : List Nat} (hxs : xs.length = n)
    (hP_xs : ∀ q : Fin bev.fe.np,
      xs[q.val]'(by omega) = (syn.P[q.val]'(by
        have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := bev.np_eq; omega)).1)
    {bs_s bs_b : List OpenBinderT}
    (hm : List.Forall₂ (MatchedBinder syn.P (syn.universes.map .param) syn.registry uK bK
      syn.unaryGadgets syn.binaryGadgets) bs_s bs_b)
    (hbs_s_cl : ∀ p ∈ bs_s, p.2.ClosedAt 0)
    (hbs_b_cl : ∀ p ∈ bs_b, p.2.ClosedAt 0)
    (hnd : (xs ++ bs_b.map Prod.fst).Nodup)
    {Δ_s Δ_b : Ctx (defAuxSigs P b syn) syn.universes.length n (n + bs_s.length)}
    (hΓs : (defAuxEnv P b syn bev)[Γ ++ Δ_s] ⊢ ok)
    (hΓb : (defAuxEnv P b syn bev)[Γ ++ Δ_b] ⊢ ok)
    (hr_s : ∀ j : Fin bs_s.length,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (LocalTele.ofCtx (Γ ++ Δ_s.take j.val (Nat.le_of_lt j.isLt)))
        (localMapT (xs ++ (bs_s.take j.val).map Prod.fst) (n + j.val))
        (OpenTerm.close bev.priv (bs_s[j]).2) (Δ_s.proj j))
    (hr_b : ∀ j : Fin bs_b.length,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (LocalTele.ofCtx (Γ ++ Δ_b.take j.val (Nat.le_of_lt (by rw [hm.length_eq]; exact j.isLt))))
        (localMapT (xs ++ (bs_b.take j.val).map Prod.fst) (n + j.val))
        (OpenTerm.close bev.priv (bs_b[j]).2) (Δ_b.proj (j.cast hm.length_eq.symm))) :
    CtxEquiv (defAuxEnv P b syn bev) (Γ ++ Δ_s) (Γ ++ Δ_b) := by
  have hE := defAuxEnv_envWF (bev := bev) hlay
  have hdefs := defAuxEnv_defRowsRead (bev := bev)
  have hgB : GadgetsOK P.rows syn.unaryGadgets syn.binaryGadgets :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨_, hregFormer⟩ := reg_closed_and_former_cv hlay bev
  have hfstEq : bs_s.map Prod.fst = bs_b.map Prod.fst := by
    apply List.ext_getElem (by simp [hm.length_eq])
    intro i h1 h2; simp only [List.getElem_map]
    exact ((List.forall₂_iff_get.mp hm).2 i (by simpa using h1) (by simpa using h2)).1
  have hgo : ∀ (k : Nat) (hk : k ≤ bs_s.length),
      CtxEquiv (defAuxEnv P b syn bev) (Γ ++ Δ_s.take k hk) (Γ ++ Δ_b.take k hk) := by
    intro k; induction k with
    | zero =>
      intro _; simpa [Ctx.take_zero] using ctxEquiv_refl hΓ
    | succ k' ih =>
      intro hk
      have hk' : k' < bs_s.length := hk
      have heq_k := ih (Nat.le_of_lt hk')
      rw [Ctx.take_succ, Ctx.take_succ]
      apply CtxEquiv.snoc heq_k
      let j_s : Fin bs_s.length := ⟨k', hk'⟩
      let j_b : Fin bs_b.length := ⟨k', hm.length_eq ▸ hk'⟩
      have hΓs_k : (defAuxEnv P b syn bev)[Γ ++ Δ_s.take k' (Nat.le_of_lt hk')] ⊢ ok :=
        ctx_wf_take_cv hΓs k' (Nat.le_of_lt hk')
      have hΓb_k : (defAuxEnv P b syn bev)[Γ ++ Δ_b.take k' (Nat.le_of_lt hk')] ⊢ ok :=
        ctx_wf_take_cv hΓb k' (Nat.le_of_lt hk')
      obtain ⟨u_s, hty_s⟩ := ctx_wf_proj_ty_cv hΓs j_s
      obtain ⟨u_b, hty_b0⟩ := ctx_wf_proj_ty_cv hΓb j_s
      have hty_b : (defAuxEnv P b syn bev)[Γ ++ Δ_s.take k' (Nat.le_of_lt hk')] ⊢
          Δ_b.proj j_s : .sort u_b :=
        ctxEquiv_toRight (ctxEquiv_symm heq_k) hty_b0
      have htake_eq : (bs_s.take k').map Prod.fst = (bs_b.take k').map Prod.fst := by
        rw [List.map_take, List.map_take, hfstEq]
      have hrs_j := hr_s j_s
      have hrb_j0 := hr_b j_b
      have hrb_j : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
          syn.universes bev.universes_nodup
          (LocalTele.ofCtx (Γ ++ Δ_s.take k' (Nat.le_of_lt hk')))
          (localMapT (xs ++ (bs_s.take k').map Prod.fst) (n + k'))
          (OpenTerm.close bev.priv (bs_b[j_b]).2) (Δ_b.proj j_s) := by
        have h1 := reads_ctxEquiv hE bev.universes_nodup
          (by rw [localTele_ofCtx_toCtx]; exact hΓb_k)
          (by rw [localTele_ofCtx_toCtx]; exact hΓs_k)
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact ctxEquiv_symm heq_k)
          (fun v => ⟨_, by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; exact hΓb_k.var v⟩)
          hrb_j0
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_b0)
        rw [htake_eq]; exact h1
      have hmb := (List.forall₂_iff_get.mp hm).2 k' hk' (by rw [← hm.length_eq]; exact hk')
      obtain ⟨_, A_s, A_b, hprAB, huK, huB⟩ := hmb
      obtain ⟨A_mid, hprMid, hMid⟩ :=
        partialRepl_two_unannotates P.denotes.nodup hregFormer hgK hprAB huK huB
      have hmid_cl : A_mid.ClosedAt 0 :=
        partialRepl_closedAt_cv hprMid (hbs_s_cl _ (List.getElem_mem hk'))
      have hb_cl : (bs_b[j_b]).2.ClosedAt 0 := hbs_b_cl _ (List.getElem_mem j_b.isLt)
      have hP_map : ∀ q : Fin bev.fe.np,
          localMapT (xs ++ (bs_s.take k').map Prod.fst) (n + k')
            (syn.P[q.val]'(by
              have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have h2 := bev.np_eq; omega)).1 = some ⟨q.val, by omega⟩ := by
        intro q
        have hnd_k : (xs ++ (bs_s.take k').map Prod.fst).Nodup := by
          rw [htake_eq]
          have hsub : List.Sublist (xs ++ (bs_b.take k').map Prod.fst) (xs ++ bs_b.map Prod.fst) :=
            List.Sublist.append (List.Sublist.refl _) ((List.take_sublist _ _).map _)
          exact hnd.sublist hsub
        have hlt : q.val < (xs ++ (bs_s.take k').map Prod.fst).length := by
          simp only [List.length_append, hxs]; omega
        have hget : (xs ++ (bs_s.take k').map Prod.fst)[q.val]'hlt =
            (syn.P[q.val]'(by
              have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have h2 := bev.np_eq; omega)).1 := by
          rw [List.getElem_append_left (by omega)]
          exact hP_xs q
        have hidx := list_idxOf?_eq_of_nodup_getElem_cv hnd_k hlt
        rw [hget] at hidx
        unfold localMapT; rw [hidx]; simp [show q.val < n + k' by omega]
      have hparam_k := paramWF_wk_tele_cv hnp hparam (Δ_s.take k' (Nat.le_of_lt hk')) hΓs_k
      obtain ⟨e_mid, hr_mid, hdeq_mid⟩ := PartialRepl.reads_exists hlay hprMid
        (by rw [localTele_ofCtx_toCtx]; exact hΓs_k) (by omega) (by omega) hP_map
        (fun q => by rw [localTele_ofCtx_letSubst]; rfl)
        (by rw [localTele_ofCtx_toCtx]; exact hparam_k)
        hrs_j
        (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_s)
      simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hdeq_mid
      rcases hMid with huB' | huK'
      · obtain ⟨_, e_b', hr_b', hdeq_b'⟩ := reads_unannotates hE hdefs hgB bev.universes_nodup
          (by rw [localTele_ofCtx_toCtx]; exact hΓs_k) hmid_cl huB' hr_mid
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hdeq_mid.right)
        simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hdeq_b'
        have huniq := reads_unique_defeq_gen hE hΓs_k
          (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓs_k)
          (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓs_k)
          (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
          (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
          hr_b' hrb_j (by rw [localTele_ofCtx_letSubst, Expr.subst_id]; exact hdeq_b'.right)
        simp only [localTele_ofCtx_letSubst, Expr.subst_id] at huniq
        exact Relation.TransGen.single ⟨_, hdeq_mid.trans (hdeq_b'.trans huniq)⟩
      · obtain ⟨_, e_mid', hr_mid', hdeq_mid'⟩ := reads_unannotates hE hdefs hgK bev.universes_nodup
          (by rw [localTele_ofCtx_toCtx]; exact hΓs_k) hb_cl huK' hrb_j
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_b)
        simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hdeq_mid'
        have huniq := reads_unique_defeq_gen hE hΓs_k
          (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓs_k)
          (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓs_k)
          (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
          (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
          hr_mid hr_mid' (by rw [localTele_ofCtx_letSubst, Expr.subst_id]; exact hdeq_mid.right)
        simp only [localTele_ofCtx_letSubst, Expr.subst_id] at huniq
        exact (Relation.TransGen.single ⟨_, hdeq_mid.trans huniq⟩).trans
          (Relation.TransGen.single ⟨_, hdeq_mid'.symm⟩)
  have hfull := hgo bs_s.length (Nat.le_refl _)
  rwa [Ctx.take_full, Ctx.take_full] at hfull

/-! ### 1.3 `LevelsIn` for specialized constructor domains, `specOpen_bindRaw`, and `Ctx.pi` congruence -/

private theorem rawUniv_paramsIn_univMkMax_cv {ps : List Name} {a b : RawUniv}
    (ha : ULevel.ParamsIn ps (ULevel.ofRaw a)) (hb : ULevel.ParamsIn ps (ULevel.ofRaw b)) :
    ULevel.ParamsIn ps (ULevel.ofRaw (univMkMax a b)) := by
  unfold univMkMax
  split
  · split
    · exact ha
    · exact hb
  · split
    · exact ha
    · split
      · exact hb
      · split
        · exact ha
        · split
          · exact hb
          · split
            · exact ha
            · split
              · split
                · exact ha
                · exact hb
              · exact ⟨ha, hb⟩

private theorem rawUniv_paramsIn_univMkImax_cv {ps : List Name} {a b : RawUniv}
    (ha : ULevel.ParamsIn ps (ULevel.ofRaw a)) (hb : ULevel.ParamsIn ps (ULevel.ofRaw b)) :
    ULevel.ParamsIn ps (ULevel.ofRaw (univMkImax a b)) := by
  unfold univMkImax
  split
  · exact rawUniv_paramsIn_univMkMax_cv ha hb
  · split
    · exact hb
    · split
      · exact hb
      · split
        · exact ha
        · exact ⟨ha, hb⟩

private theorem univCopy_paramsIn_cv {kLevels ps : List Name} {ls : List RawUniv}
    (hls : ∀ u ∈ ls, ULevel.ParamsIn ps (ULevel.ofRaw u)) :
    ∀ {u u' : RawUniv} {r : Bool},
      ULevel.ParamsIn kLevels (ULevel.ofRaw u) →
      univCopy kLevels ls u = some (u', r) →
      ULevel.ParamsIn ps (ULevel.ofRaw u')
  | .zero, _, _, _, h => by cases h; trivial
  | .succ a, _, _, hu, h => by
    simp only [univCopy, Option.map_eq_some_iff] at h
    obtain ⟨⟨a', r'⟩, ha, heq⟩ := h
    have ha' := univCopy_paramsIn_cv (u := a) hls hu ha
    cases r' <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
    · have hno : ∀ {w w' : RawUniv}, ULevel.ParamsIn kLevels (ULevel.ofRaw w) →
          univCopy kLevels ls w = some (w', false) → ULevel.ParamsIn ps (ULevel.ofRaw w) := by
        intro w; induction w with
        | zero => intro _ _ _; trivial
        | succ x ih =>
          intro w' hx hw
          simp only [univCopy, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, heqx⟩ := hw
          cases rx
          · exact ih hx hxc
          · simp at heqx
        | max x y ihx ihy =>
          intro w' ⟨hx, hy⟩ hw
          simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, ⟨y', ry⟩, hyc, heqxy⟩ := hw
          cases rx <;> cases ry <;> simp at heqxy
          exact ⟨ihx hx hxc, ihy hy hyc⟩
        | imax x y ihx ihy =>
          intro w' ⟨hx, hy⟩ hw
          simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, ⟨y', ry⟩, hyc, heqxy⟩ := hw
          cases rx <;> cases ry <;> simp at heqxy
          exact ⟨ihx hx hxc, ihy hy hyc⟩
        | param n =>
          intro w' hn hw
          simp only [univCopy] at hw
          cases hidx : kLevels.idxOf? n with
          | none => exact absurd hn (List.idxOf?_eq_none_iff.mp hidx)
          | some i =>
            rw [hidx] at hw; simp only [Option.map_eq_some_iff] at hw
            obtain ⟨_, _, heqn⟩ := hw; cases heqn
      rw [← heq.1]; exact hno (w := a) hu ha
    · rw [← heq.1]; exact ha'
  | .max a b, _, _, ⟨hua, hub⟩, h => by
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨a', ra⟩, ha, ⟨b', rb⟩, hb, heq⟩ := h
    have ha' := univCopy_paramsIn_cv hls hua ha
    have hb' := univCopy_paramsIn_cv hls hub hb
    cases ra <;> cases rb <;> simp only [Bool.or_true, Bool.or_false,
      ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
    · have hno : ∀ {w w' : RawUniv}, ULevel.ParamsIn kLevels (ULevel.ofRaw w) →
          univCopy kLevels ls w = some (w', false) → ULevel.ParamsIn ps (ULevel.ofRaw w) := by
        intro w; induction w with
        | zero => intro _ _ _; trivial
        | succ x ih =>
          intro w' hx hw
          simp only [univCopy, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, heqx⟩ := hw
          cases rx
          · exact ih hx hxc
          · simp at heqx
        | max x y ihx ihy =>
          intro w' ⟨hx, hy⟩ hw
          simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, ⟨y', ry⟩, hyc, heqxy⟩ := hw
          cases rx <;> cases ry <;> simp at heqxy
          exact ⟨ihx hx hxc, ihy hy hyc⟩
        | imax x y ihx ihy =>
          intro w' ⟨hx, hy⟩ hw
          simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, ⟨y', ry⟩, hyc, heqxy⟩ := hw
          cases rx <;> cases ry <;> simp at heqxy
          exact ⟨ihx hx hxc, ihy hy hyc⟩
        | param n =>
          intro w' hn hw
          simp only [univCopy] at hw
          cases hidx : kLevels.idxOf? n with
          | none => exact absurd hn (List.idxOf?_eq_none_iff.mp hidx)
          | some i =>
            rw [hidx] at hw; simp only [Option.map_eq_some_iff] at hw
            obtain ⟨_, _, heqn⟩ := hw; cases heqn
      rw [← heq.1]; exact ⟨hno hua ha, hno hub hb⟩
    · rw [← heq.1]; exact rawUniv_paramsIn_univMkMax_cv ha' hb'
    · rw [← heq.1]; exact rawUniv_paramsIn_univMkMax_cv ha' hb'
    · rw [← heq.1]; exact rawUniv_paramsIn_univMkMax_cv ha' hb'
  | .imax a b, _, _, ⟨hua, hub⟩, h => by
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨a', ra⟩, ha, ⟨b', rb⟩, hb, heq⟩ := h
    have ha' := univCopy_paramsIn_cv hls hua ha
    have hb' := univCopy_paramsIn_cv hls hub hb
    cases ra <;> cases rb <;> simp only [Bool.or_true, Bool.or_false,
      ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
    · have hno : ∀ {w w' : RawUniv}, ULevel.ParamsIn kLevels (ULevel.ofRaw w) →
          univCopy kLevels ls w = some (w', false) → ULevel.ParamsIn ps (ULevel.ofRaw w) := by
        intro w; induction w with
        | zero => intro _ _ _; trivial
        | succ x ih =>
          intro w' hx hw
          simp only [univCopy, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, heqx⟩ := hw
          cases rx
          · exact ih hx hxc
          · simp at heqx
        | max x y ihx ihy =>
          intro w' ⟨hx, hy⟩ hw
          simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, ⟨y', ry⟩, hyc, heqxy⟩ := hw
          cases rx <;> cases ry <;> simp at heqxy
          exact ⟨ihx hx hxc, ihy hy hyc⟩
        | imax x y ihx ihy =>
          intro w' ⟨hx, hy⟩ hw
          simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hw
          obtain ⟨⟨x', rx⟩, hxc, ⟨y', ry⟩, hyc, heqxy⟩ := hw
          cases rx <;> cases ry <;> simp at heqxy
          exact ⟨ihx hx hxc, ihy hy hyc⟩
        | param n =>
          intro w' hn hw
          simp only [univCopy] at hw
          cases hidx : kLevels.idxOf? n with
          | none => exact absurd hn (List.idxOf?_eq_none_iff.mp hidx)
          | some i =>
            rw [hidx] at hw; simp only [Option.map_eq_some_iff] at hw
            obtain ⟨_, _, heqn⟩ := hw; cases heqn
      rw [← heq.1]; exact ⟨hno hua ha, hno hub hb⟩
    · rw [← heq.1]; exact rawUniv_paramsIn_univMkImax_cv ha' hb'
    · rw [← heq.1]; exact rawUniv_paramsIn_univMkImax_cv ha' hb'
    · rw [← heq.1]; exact rawUniv_paramsIn_univMkImax_cv ha' hb'
  | .param n, _, _, hn, h => by
    simp only [univCopy] at h
    cases hidx : kLevels.idxOf? n with
    | none => exact absurd hn (List.idxOf?_eq_none_iff.mp hidx)
    | some k =>
      rw [hidx] at h; dsimp only at h
      cases hget : ls[k]? with
      | none => rw [hget] at h; cases h
      | some u₀ =>
        rw [hget] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hls u₀ (List.mem_of_getElem? hget)

private theorem dexpr_copyLevels_levelsIn_cv {kLevels ps : List Name} {ls : List RawUniv}
    {priv : Nat → Name} (hls : ∀ u ∈ ls, ULevel.ParamsIn ps (ULevel.ofRaw u)) :
    ∀ {d d' : DExpr SessionHead},
      Term.LevelsIn kLevels (OpenTerm.close priv (dexprToOpen d)) →
      DExpr.copyLevels kLevels ls d = some d' →
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen d'))
  | .bound _, _, _, h => by cases h; trivial
  | .natLit _, _, _, h => by cases h; trivial
  | .strLit _, _, _, h => by cases h; trivial
  | .sort u, _, hu, h => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨⟨u', _⟩, hc, rfl⟩ := h
    exact univCopy_paramsIn_cv hls hu hc
  | .const hd us, _, hus, h => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨us', hus', rfl⟩ := h
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨u', hu', rfl⟩ := hl
    have hgo : ∀ {xs ys : List RawUniv},
        (∀ x ∈ xs, ULevel.ParamsIn kLevels (ULevel.ofRaw x)) →
        xs.mapM (fun u => (univCopy kLevels ls u).map Prod.fst) = some ys →
        ∀ y ∈ ys, ULevel.ParamsIn ps (ULevel.ofRaw y) := by
      intro xs; induction xs with
      | nil => intro ys _ hm y hy; cases hm; cases hy
      | cons x xs' ih =>
        intro ys hxs hm y hy
        simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
          Option.map_eq_some_iff] at hm
        obtain ⟨y₀, ⟨⟨_, r₀⟩, hx, rfl⟩, ys', hxs', rfl⟩ := hm
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact univCopy_paramsIn_cv hls (hxs x (List.mem_cons_self ..)) hx
        · exact ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hxs' y hy'
    exact hgo (fun x hx => hus (ULevel.ofRaw x) (List.mem_map.mpr ⟨x, hx, rfl⟩)) hus' u' hu'
  | .app f a, _, ⟨hf0, ha0⟩, h => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf, a', ha, rfl⟩ := h
    exact ⟨dexpr_copyLevels_levelsIn_cv hls hf0 hf, dexpr_copyLevels_levelsIn_cv hls ha0 ha⟩
  | .lam t b, _, ⟨ht0, hb0⟩, h => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, b', hb, rfl⟩ := h
    exact ⟨dexpr_copyLevels_levelsIn_cv hls ht0 ht, dexpr_copyLevels_levelsIn_cv hls hb0 hb⟩
  | .pi t b, _, ⟨ht0, hb0⟩, h => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, b', hb, rfl⟩ := h
    exact ⟨dexpr_copyLevels_levelsIn_cv hls ht0 ht, dexpr_copyLevels_levelsIn_cv hls hb0 hb⟩
  | .letE t v b, _, ⟨ht0, hv0, hb0⟩, h => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht, v', hv, b', hb, rfl⟩ := h
    exact ⟨dexpr_copyLevels_levelsIn_cv hls ht0 ht, dexpr_copyLevels_levelsIn_cv hls hv0 hv,
      dexpr_copyLevels_levelsIn_cv hls hb0 hb⟩
  | .proj o i s, _, hs0, h => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨s', hs, rfl⟩ := h
    dsimp only [dexprToOpen, OpenTerm.ofDExpr, OpenTerm.close, Term.LevelsIn] at hs0
    exact dexpr_copyLevels_levelsIn_cv (d := s) (d' := s') hls hs0 hs

private theorem dexpr_lift_levelsIn_cv {ps : List Name} {priv : Nat → Name} :
    ∀ (d : DExpr SessionHead) (amt cutoff : Nat),
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen d)) →
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen (DExpr.lift amt cutoff d)))
  | .bound i, amt, cutoff, _ => by
    unfold DExpr.lift; split <;> trivial
  | .natLit _, _, _, _ => trivial
  | .strLit _, _, _, _ => trivial
  | .sort _, _, _, h => h
  | .const _ _, _, _, h => h
  | .app f a, amt, cutoff, ⟨h1, h2⟩ =>
    ⟨dexpr_lift_levelsIn_cv f amt cutoff h1, dexpr_lift_levelsIn_cv a amt cutoff h2⟩
  | .lam t b, amt, cutoff, ⟨h1, h2⟩ =>
    ⟨dexpr_lift_levelsIn_cv t amt cutoff h1, dexpr_lift_levelsIn_cv b amt (cutoff + 1) h2⟩
  | .pi t b, amt, cutoff, ⟨h1, h2⟩ =>
    ⟨dexpr_lift_levelsIn_cv t amt cutoff h1, dexpr_lift_levelsIn_cv b amt (cutoff + 1) h2⟩
  | .letE t v b, amt, cutoff, ⟨h1, h2, h3⟩ =>
    ⟨dexpr_lift_levelsIn_cv t amt cutoff h1, dexpr_lift_levelsIn_cv v amt cutoff h2,
      dexpr_lift_levelsIn_cv b amt (cutoff + 1) h3⟩
  | .proj _ _ s, amt, cutoff, h => dexpr_lift_levelsIn_cv s amt cutoff h

private theorem dexpr_instTerms_levelsIn_cv {ps : List Name} {priv : Nat → Name}
    {ds : List (DExpr SessionHead)}
    (hds : ∀ q ∈ ds, Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen q))) :
    ∀ (d : DExpr SessionHead) (depth : Nat),
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen d)) →
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen (DExpr.instTerms ds depth d)))
  | .bound idx, depth, _ => by
    dsimp [DExpr.instTerms]
    split
    · trivial
    · split
      · exact dexpr_lift_levelsIn_cv _ depth 0 (hds _ (List.getElem_mem _))
      · trivial
  | .natLit _, _, _ => trivial
  | .strLit _, _, _ => trivial
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .app f a, depth, ⟨h1, h2⟩ =>
    ⟨dexpr_instTerms_levelsIn_cv hds f depth h1, dexpr_instTerms_levelsIn_cv hds a depth h2⟩
  | .lam t b, depth, ⟨h1, h2⟩ =>
    ⟨dexpr_instTerms_levelsIn_cv hds t depth h1, dexpr_instTerms_levelsIn_cv hds b (depth + 1) h2⟩
  | .pi t b, depth, ⟨h1, h2⟩ =>
    ⟨dexpr_instTerms_levelsIn_cv hds t depth h1, dexpr_instTerms_levelsIn_cv hds b (depth + 1) h2⟩
  | .letE t v b, depth, ⟨h1, h2, h3⟩ =>
    ⟨dexpr_instTerms_levelsIn_cv hds t depth h1, dexpr_instTerms_levelsIn_cv hds v depth h2,
      dexpr_instTerms_levelsIn_cv hds b (depth + 1) h3⟩
  | .proj _ _ s, depth, h => dexpr_instTerms_levelsIn_cv hds s depth h

private theorem dexpr_piDomainAt_levelsIn_cv {ps : List Name} {priv : Nat → Name} :
    ∀ {d dom : DExpr SessionHead} {g : Nat},
      DExpr.piDomainAt d g = some dom →
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen d)) →
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen dom))
  | .pi A _, _, 0, h, ⟨hA, _⟩ => by cases h; exact hA
  | .pi _ B, _, _ + 1, h, ⟨_, hB⟩ => dexpr_piDomainAt_levelsIn_cv (d := B) h hB
  | .bound _, _, _, h, _ | .sort _, _, _, h, _ | .const _ _, _, _, h, _
  | .app _ _, _, _, h, _ | .lam _ _, _, _, h, _ | .letE _ _ _, _, _, h, _
  | .proj _ _ _, _, _, h, _ | .natLit _, _, _, h, _ | .strLit _, _, _, h, _ => by cases h

private theorem openAtDepth_levelsIn_cv {ps : List Name} {priv : Nat → Name} (xs : List Nat)
    {t : OpenTerm} (cb : Nat) (ht : Term.LevelsIn ps (OpenTerm.close priv t)) :
    Term.LevelsIn ps (OpenTerm.close priv (openAtDepth cb xs t)) :=
  openTerm_levelsIn_mapVars_cv
    (fun d i => by
      change Term.LevelsIn ps (OpenTerm.close priv (if h : _ then _ else _))
      split <;> dsimp [OpenTerm.close, Term.LevelsIn])
    (fun _ _ => by dsimp [OpenTerm.close, Term.LevelsIn]) 0 ht

private theorem specOpen_bindRaw_cv {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {xs : List Nat} {bs : List OpenBinderT} {z : OpenTerm}
    (hθ_bs : ∀ p ∈ bs, θ p.1 = none)
    (hθ_no : ∀ p ∈ bs, ∀ x q, θ x = some q → q.freeIn (fl p.1) = false)
    (hfl_inj : ∀ p ∈ bs, ∀ x ∈ xs ++ bs.map Prod.fst, x ≠ p.1 → θ x = none → fl x ≠ fl p.1)
    (hbind_sc : ∀ k ≤ bs.length,
      ScopedT (xs ++ (bs.take k).map Prod.fst) (OpenTermH.bindRaw false (bs.drop k) z)) :
    specOpen kLevels us θ fl (OpenTermH.bindRaw false bs z) =
      OpenTermH.bindRaw false (bs.map fun p => (fl p.1, specOpen kLevels us θ fl p.2))
        (specOpen kLevels us θ fl z) := by
  induction bs generalizing xs with
  | nil => rfl
  | cons p bs' ih =>
    rcases p with ⟨i, A⟩
    have hθi : θ i = none := hθ_bs (i, A) (List.mem_cons_self ..)
    have hθ_no_i := hθ_no (i, A) (List.mem_cons_self ..)
    have hsc_body : ScopedT (xs ++ [i]) (OpenTermH.bindRaw false bs' z) := by
      simpa using hbind_sc 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hsc_all : ScopedT (xs ++ i :: bs'.map Prod.fst) (OpenTermH.bindRaw false bs' z) := by
      have hsub : ∀ y ∈ xs ++ [i], y ∈ xs ++ i :: bs'.map Prod.fst := by
        intro y hy
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact List.mem_append_left _ hy1
        · rw [List.mem_singleton] at hy2; subst hy2
          exact List.mem_append_right _ (List.mem_cons_self ..)
      have hmono : ∀ (t : OpenTerm), ScopedT (xs ++ [i]) t → ScopedT (xs ++ i :: bs'.map Prod.fst) t := by
        intro t; induction t with
        | free y => exact fun hy => hsub y hy
        | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; trivial
        | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
        | letE _ _ _ ih1 ih2 ih3 => intro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
        | proj _ _ _ ih => exact ih
      exact hmono _ hsc_body
    have habs : specOpen kLevels us θ fl ((OpenTermH.bindRaw false bs' z).abstractOne i) =
        (specOpen kLevels us θ fl (OpenTermH.bindRaw false bs' z)).abstractOne (fl i) := by
      have hgo : ∀ (t : OpenTerm) (d : Nat), ScopedT (xs ++ i :: bs'.map Prod.fst) t →
          specOpen kLevels us θ fl (t.mapVars (fun _ k => .bound k) (fun d' j => if j = i then .bound d' else .free j) d) =
            (specOpen kLevels us θ fl t).mapVars (fun _ k => .bound k) (fun d' j => if j = fl i then .bound d' else .free j) d := by
        intro t; induction t with
        | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
        | free x =>
          intro d hx
          dsimp only [OpenTermH.mapVars]
          by_cases hxi : x = i
          · subst hxi
            simp only [↓reduceIte, specOpen, hθi, OpenTermH.mapVars]
          · simp only [hxi, ↓reduceIte]
            cases hθx : θ x with
            | none =>
              have hne : fl x ≠ fl i := hfl_inj (i, A) (List.mem_cons_self ..) x hx hxi hθx
              simp only [specOpen, hθx, OpenTermH.mapVars, hne, ↓reduceIte]
            | some q =>
              simp only [specOpen, hθx]
              have hnf : q.freeIn (fl i) = false := hθ_no_i x q hθx
              have hq : ∀ (r : OpenTerm) (d' : Nat), r.freeIn (fl i) = false →
                  r.mapVars (fun _ k => .bound k) (fun d'' j => if j = fl i then .bound d'' else .free j) d' = r := by
                intro r; induction r with
                | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
                | free y =>
                  intro d' hy
                  have hne : y ≠ fl i := fun hEq => by subst hEq; simp [OpenTermH.freeIn] at hy
                  simp [OpenTermH.mapVars, hne]
                | app _ _ ih1 ih2 =>
                  intro d' hy; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hy
                  exact congrArg₂ OpenTermH.app (ih1 d' hy.1) (ih2 d' hy.2)
                | lam _ _ ih1 ih2 =>
                  intro d' hy; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hy
                  exact congrArg₂ OpenTermH.lam (ih1 d' hy.1) (ih2 (d' + 1) hy.2)
                | pi _ _ ih1 ih2 =>
                  intro d' hy; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hy
                  exact congrArg₂ OpenTermH.pi (ih1 d' hy.1) (ih2 (d' + 1) hy.2)
                | letE _ _ _ ih1 ih2 ih3 =>
                  intro d' hy; simp only [OpenTermH.freeIn, Bool.or_eq_false_iff] at hy
                  change OpenTermH.letE _ _ _ = OpenTermH.letE _ _ _
                  rw [ih1 d' hy.1.1, ih2 d' hy.1.2, ih3 (d' + 1) hy.2]
                | proj _ _ _ ih => intro d' hy; exact congrArg (OpenTermH.proj _ _) (ih d' hy)
              exact (hq q d hnf).symm
        | app _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact congrArg₂ OpenTermH.app (ih1 d h1) (ih2 d h2)
        | lam _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact congrArg₂ OpenTermH.lam (ih1 d h1) (ih2 (d + 1) h2)
        | pi _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact congrArg₂ OpenTermH.pi (ih1 d h1) (ih2 (d + 1) h2)
        | letE _ _ _ ih1 ih2 ih3 =>
          intro d ⟨h1, h2, h3⟩
          change OpenTermH.letE _ _ _ = OpenTermH.letE _ _ _
          rw [ih1 d h1, ih2 d h2, ih3 (d + 1) h3]
        | proj _ _ _ ih => intro d h1; exact congrArg (OpenTermH.proj _ _) (ih d h1)
      exact hgo _ 0 hsc_all
    change OpenTermH.pi (specOpen kLevels us θ fl A)
        (specOpen kLevels us θ fl ((OpenTermH.bindRaw false bs' z).abstractOne i)) =
      OpenTermH.pi (specOpen kLevels us θ fl A)
        ((OpenTermH.bindRaw false (bs'.map fun p => (fl p.1, specOpen kLevels us θ fl p.2))
          (specOpen kLevels us θ fl z)).abstractOne (fl i))
    rw [habs]
    congr 2
    exact ih (xs := xs ++ [i])
      (fun q hq => hθ_bs q (List.mem_cons_of_mem _ hq))
      (fun q hq => hθ_no q (List.mem_cons_of_mem _ hq))
      (fun q hq x hx => hfl_inj q (List.mem_cons_of_mem _ hq) x (by simpa [List.append_assoc] using hx))
      (fun k hk => by simpa [List.append_assoc] using hbind_sc (k + 1) (Nat.succ_le_succ hk))

/-- Iterated `Ctx.pi` type equivalence along `CtxEquiv`. -/
private theorem ctx_pi_typeEq_ctxEquiv_cv {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} :
    ∀ {m : Nat} {Γ : Ctx ζ ℓ 0 a}
      {Δ₁ Δ₂ : Ctx ζ ℓ a (a + m)}
      {B₁ B₂ : Expr ζ ℓ (a + m)},
      (E[Γ ++ Δ₁] ⊢ ok) → (E[Γ ++ Δ₂] ⊢ ok) →
      CtxEquiv E (Γ ++ Δ₁) (Γ ++ Δ₂) →
      (E[Γ ++ Δ₁] ⊢ B₁ ≡ B₂ typ) →
      (E[Γ] ⊢ Ctx.pi B₁ Δ₁ ≡ Ctx.pi B₂ Δ₂ typ) := by
  intro m Γ Δ₁
  induction Δ₁ using Tele.addInduction with
  | nil =>
    intro Δ₂ B₁ B₂ _ _ _ hB
    have hle : ∀ {x y : Nat}, Tele (Expr ζ ℓ) x y → x ≤ y := by
      intro x y t; induction t with
      | nil => exact Nat.le_refl _
      | snoc _ _ ih => exact Nat.le_succ_of_le ih
    have hnil : ∀ {Δ : Ctx ζ ℓ a a} {X Y : Expr ζ ℓ a},
        (E[Γ ++ (Tele.nil : Ctx ζ ℓ a a)] ⊢ X ≡ Y typ) → (E[Γ] ⊢ X ≡ Ctx.pi Y Δ typ) := by
      intro Δ X Y hXY; cases Δ with
      | nil => exact hXY
      | snoc Δ' _ => exact absurd (hle Δ') (by omega)
    exact hnil hB
  | snoc m' Δ₁' A₁ ih =>
    intro Δ₂ B₁ B₂ hΓ₁ hΓ₂ heq hB
    cases Δ₂ with
    | snoc Δ₂' A₂ =>
      cases heq with
      | snoc heq' hA =>
        cases hΓ₁ with
        | snoc hΓ₁' hA1w =>
          obtain ⟨uA1, hA1⟩ := hA1w
          cases hΓ₂ with
          | snoc hΓ₂' _ =>
            have hB_pi : E[Γ ++ Δ₁'] ⊢ .forallE A₁ B₁ ≡ .forallE A₂ B₂ typ := by
              have hpart1 : E[Γ ++ Δ₁'] ⊢ .forallE A₁ B₁ ≡ .forallE A₁ B₂ typ := by
                induction hB with
                | single h =>
                  obtain ⟨u, hu⟩ := h
                  exact Relation.TransGen.single ⟨.imax uA1 u, Defeq.forallEDF hA1 hu hu⟩
                | tail _ h ihB =>
                  obtain ⟨u, hu⟩ := h
                  exact ihB.trans (Relation.TransGen.single ⟨.imax uA1 u, Defeq.forallEDF hA1 hu hu⟩)
              have ⟨uB2, hB2⟩ : ∃ uB2, E[(Γ ++ Δ₁').snoc A₁] ⊢ B₂ : .sort uB2 := by
                cases hB with
                | single h => obtain ⟨u, hu⟩ := h; exact ⟨u, hu.right⟩
                | tail _ h => obtain ⟨u, hu⟩ := h; exact ⟨u, hu.right⟩
              have hpart2 : E[Γ ++ Δ₁'] ⊢ .forallE A₁ B₂ ≡ .forallE A₂ B₂ typ := by
                have hgo : ∀ {X Y : Expr ζ ℓ (a + m')},
                    (E[Γ ++ Δ₁'] ⊢ X ≡ Y typ) →
                    (E[(Γ ++ Δ₁').snoc X] ⊢ B₂ : .sort uB2) →
                    (E[Γ ++ Δ₁'] ⊢ .forallE X B₂ ≡ .forallE Y B₂ typ) ∧
                    (E[(Γ ++ Δ₁').snoc Y] ⊢ B₂ : .sort uB2) := by
                  intro X Y hXY
                  induction hXY with
                  | single h =>
                    intro hBX
                    obtain ⟨uX, huX⟩ := h
                    have hBY : E[(Γ ++ Δ₁').snoc _] ⊢ B₂ : .sort uB2 :=
                      ctxEquiv_toRight (CtxEquiv.snoc (ctxEquiv_refl hΓ₁') (Relation.TransGen.single ⟨uX, huX⟩)) hBX
                    exact ⟨Relation.TransGen.single ⟨.imax uX uB2, Defeq.forallEDF huX hBX hBY⟩, hBY⟩
                  | tail _ h ihXY =>
                    intro hBX
                    obtain ⟨h1, hBM⟩ := ihXY hBX
                    obtain ⟨uM, huM⟩ := h
                    have hBY : E[(Γ ++ Δ₁').snoc _] ⊢ B₂ : .sort uB2 :=
                      ctxEquiv_toRight (CtxEquiv.snoc (ctxEquiv_refl hΓ₁') (Relation.TransGen.single ⟨uM, huM⟩)) hBM
                    exact ⟨h1.trans (Relation.TransGen.single ⟨.imax uM uB2, Defeq.forallEDF huM hBM hBY⟩), hBY⟩
                exact (hgo hA hB2).1
              exact hpart1.trans hpart2
            exact ih hΓ₁' hΓ₂' heq' hB_pi

/-! ### 2. §2.1 container ordinary walk setup (`ordIdsOfEntry`, `aux_ord_walk_setup`) -/

/-- Free variable IDs of the first `k` positional ordinary fields of container constructor `(a, c)`. -/
def ordIdsOfEntry {P : Pred} {b : BlockDecl} {syn : BlockSyn b} (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) : List Nat :=
  (List.finRange k).map fun i =>
    ((syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))[wr bev a c (i.castLE hk)]).1

private theorem ordIdsOfEntry_length {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    (ordIdsOfEntry bev a c k hk).length = k := by
  simp [ordIdsOfEntry]

private theorem ordIdsOfEntry_sublist_take {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hprov : P.Provenance) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c k hk).Nodup := by
  obtain ⟨inst⟩ := hprov (bev.entry a).η (auxEntry_not_seed P b syn bev a)
  have hopen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  have hnd_all : (syn.P.map Prod.fst ++
      (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).map Prod.fst).Nodup :=
    hopen.2.2.2.2.1
  have hndP : (syn.P.map Prod.fst).Nodup := (List.nodup_append.mp hnd_all).1
  have hndF : ((syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).map Prod.fst).Nodup :=
    (List.nodup_append.mp hnd_all).2.1
  have hdisj := (List.nodup_append.mp hnd_all).2.2
  rw [List.nodup_append]
  refine ⟨hndP, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j heq
    simp only [ordIdsOfEntry, List.getElem_map, List.getElem_finRange] at heq
    have hinjF := List.nodup_iff_injective_getElem.mp hndF
    have hwrEq : wr bev a c ⟨i.val, by have := i.isLt; simp [ordIdsOfEntry] at this; omega⟩ =
        wr bev a c ⟨j.val, by have := j.isLt; simp [ordIdsOfEntry] at this; omega⟩ := by
      have h1 := hinjF (a₁ := (wr bev a c ⟨i.val, by have := i.isLt; simp [ordIdsOfEntry] at this; omega⟩).cast (by simp))
        (a₂ := (wr bev a c ⟨j.val, by have := j.isLt; simp [ordIdsOfEntry] at this; omega⟩).cast (by simp))
        (by simpa using heq)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    by_cases hlt : i.val < j.val
    · have hmono := inst.perm_ord_mono (bev.entryDecor_eq a) (bev.entry a).sort c
        ⟨i.val, by have := i.isLt; simp [ordIdsOfEntry] at this; omega⟩
        ⟨j.val, by have := j.isLt; simp [ordIdsOfEntry] at this; omega⟩ hlt
      have hveq : (wr bev a c ⟨i.val, by have := i.isLt; simp [ordIdsOfEntry] at this; omega⟩).val =
          (wr bev a c ⟨j.val, by have := j.isLt; simp [ordIdsOfEntry] at this; omega⟩).val :=
        congrArg Fin.val hwrEq
      simp only [wr, Fin.val_cast] at hveq
      exact absurd hveq (Nat.ne_of_lt hmono)
    · by_cases hgt : j.val < i.val
      · have hmono := inst.perm_ord_mono (bev.entryDecor_eq a) (bev.entry a).sort c
          ⟨j.val, by have := j.isLt; simp [ordIdsOfEntry] at this; omega⟩
          ⟨i.val, by have := i.isLt; simp [ordIdsOfEntry] at this; omega⟩ hgt
        have hveq : (wr bev a c ⟨i.val, by have := i.isLt; simp [ordIdsOfEntry] at this; omega⟩).val =
            (wr bev a c ⟨j.val, by have := j.isLt; simp [ordIdsOfEntry] at this; omega⟩).val :=
          congrArg Fin.val hwrEq
        simp only [wr, Fin.val_cast] at hveq
        exact absurd hveq.symm (Nat.ne_of_lt hmono)
      · exact Fin.ext (by omega)
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact hdisj x hx _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)

/-- `ordToDefAuxRen` aligns `localMapT` on `ordIdsBefore ... (ordCut k hk)` with `localMapT` on
`ordIdsOfEntry ... k hk`. -/
private theorem ordToDefAuxRen_localMapT {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hprov : P.Provenance) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    let j := Fin.natAdd b.types.length a
    let c_aux := c.cast (bev.dims_aux_ctors a)
    let ev := bev.ctor j c_aux
    ∀ y v,
      localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c k hk))
        (bev.fe.np + (ev.ordBefore (ordCut bev a c k hk)).length) y = some v →
      localMapT (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c k hk) (bev.fe.np + k) y =
        some (ordToDefAuxRen hlay bev hprov a c k hk v) := by
  intro j c_aux ev y v hloc
  have hnp : syn.P.length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq; omega
  have hnd_dst : (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c k hk).Nodup :=
    ordIdsOfEntry_sublist_take hlay bev hprov a c k hk
  have hordCut := ordBefore_ordCut hlay bev hprov a c k hk
  have hlenEq : (ev.ordBefore (ordCut bev a c k hk)).length = (nonChildBefore bev a c k hk).length := by
    have := congrArg List.length hordCut; simpa only [List.length_map] using this
  unfold localMapT at hloc
  cases hidx : (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c k hk)).idxOf? y with
  | none => rw [hidx] at hloc; cases hloc
  | some idx =>
    simp only [hidx] at hloc
    split at hloc
    · next hlt =>
      cases hloc
      have hlt_src := (List.idxOf?_eq_some_iff.mp hidx).1
      have hy_eq := (List.idxOf?_eq_some_iff.mp hidx).2.1
      by_cases h1 : idx < bev.fe.np
      · have hlt_dst : idx < (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c k hk).length := by
          simp only [List.length_append, List.length_map, hnp]; omega
        have hget_dst : (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c k hk)[idx]'hlt_dst = y := by
          rw [List.getElem_append_left (by simp [hnp, h1])]
          have hget_src : (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c k hk))[idx]'hlt_src =
              (syn.P.map Prod.fst)[idx]'(by simp [hnp, h1]) :=
            List.getElem_append_left (by simp [hnp, h1])
          rw [← hget_src, hy_eq]
        have hidx2 := list_idxOf?_eq_of_nodup_getElem_cv hnd_dst hlt_dst
        rw [hget_dst] at hidx2
        unfold localMapT ordToDefAuxRen
        rw [hidx2]; simp [h1, show idx < bev.fe.np + k by omega]
      · let i := idx - bev.fe.np
        have hi_lt : i < (ev.ordBefore (ordCut bev a c k hk)).length := by omega
        have hi_nc : i < (nonChildBefore bev a c k hk).length := by omega
        let f' := (nonChildBefore bev a c k hk)[i]'hi_nc
        have hval_eq : ((ev.ordBefore (ordCut bev a c k hk))[i]'hi_lt).val =
            (wr bev a c (f'.castLE hk)).val := by
          have hget := congrArg (fun l => l[i]?) hordCut
          have hi_lt' : i < ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore (ordCut bev a c k hk)).length := hi_lt
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi_lt', List.getElem?_eq_getElem hi_nc,
            Option.map_some, Option.some.injEq] at hget
          exact hget
        have hlt_dst : bev.fe.np + f'.val < (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c k hk).length := by
          simp only [List.length_append, List.length_map, ordIdsOfEntry_length, hnp]; omega
        have hget_src : (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c k hk))[idx]'hlt_src =
            ((syn.fields j c_aux)[((ev.ordBefore (ordCut bev a c k hk))[i]'hi_lt).val]'(by
              rw [← bev.dims_ctor]; exact ((ev.ordBefore (ordCut bev a c k hk))[i]'hi_lt).isLt)).1 := by
          rw [List.getElem_append_right (by simp [hnp]; omega)]
          simp only [ordIdsBefore, List.getElem_map, List.length_map, hnp]
          rfl
        have hget_dst : (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c k hk)[bev.fe.np + f'.val]'hlt_dst = y := by
          rw [List.getElem_append_right (by simp [hnp])]
          simp only [ordIdsOfEntry, List.getElem_map, List.getElem_finRange, List.length_map, hnp,
            Nat.add_sub_cancel_left]
          rw [← hy_eq, hget_src]
          have hgetEq := congrArg (fun idx => ((syn.fields j c_aux)[idx]?).map Prod.fst) hval_eq.symm
          have h1' : (wr bev a c (f'.castLE hk)).val < (syn.fields j c_aux).length := (wr bev a c (f'.castLE hk)).isLt
          have h2' : ((ev.ordBefore (ordCut bev a c k hk))[i]'hi_lt).val < (syn.fields j c_aux).length := by
            rw [← bev.dims_ctor]; exact ((ev.ordBefore (ordCut bev a c k hk))[i]'hi_lt).isLt
          simp only [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2', Option.map_some,
            Option.some.injEq] at hgetEq
          exact hgetEq
        have hidx2 := list_idxOf?_eq_of_nodup_getElem_cv hnd_dst hlt_dst
        rw [hget_dst] at hidx2
        unfold localMapT ordToDefAuxRen
        rw [hidx2]
        simp only [h1, ↓reduceDIte, show bev.fe.np + f'.val < bev.fe.np + k by omega]
        rfl
    · cases hloc

/-- Helper: maximum element of a `List Nat` plus 1 is strictly greater than every element. -/
private theorem lt_list_max_succ_cv (l : List Nat) (x : Nat) (hx : x ∈ l) :
    x < l.foldl max 0 + 1 := by
  have hgo : ∀ (xs : List Nat) (acc : Nat),
      (acc ≤ xs.foldl max acc) ∧ (∀ y ∈ xs, y ≤ xs.foldl max acc) := by
    intro xs; induction xs with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro acc
      have ⟨h1, h2⟩ := ih (max acc a)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 y hy'
  exact Nat.lt_succ_of_le ((hgo l 0).2 x hx)

/-- Helper: `GadgetsOK` is monotone under row list inclusion. -/
private theorem gadgetsOK_mono_cv {rows₁ rows₂ : List Row} (hsub : ∀ r ∈ rows₁, r ∈ rows₂)
    {unary binary : List Name} (hg : GadgetsOK rows₁ unary binary) :
    GadgetsOK rows₂ unary binary :=
  ⟨fun n hn => let ⟨r, hr, rest⟩ := hg.1 n hn; ⟨r, hsub r hr, rest⟩,
   fun n hn => let ⟨r, hr, rest⟩ := hg.2 n hn; ⟨r, hsub r hr, rest⟩⟩

/-- Helper: `Rows` definitions in `P₀` satisfy the `specOrigin_step_noConst_cv` row condition. -/
private theorem pred_defRows_specOrigin_cv {P₀ : Pred} {bK : BlockDecl} {synK : BlockSyn bK}
    (bevK : BlockEv P₀ bK synK) :
    ∀ r ∈ P₀.rows, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.name ∉ bK.types.map (·.sig.name) ∧ r.params.Nodup ∧ Term.LevelsIn r.params v ∧
      (∀ z, v.toOpen.freeIn z = false) ∧ v.NoConstInCV (bK.types.map (·.sig.name)) := by
  have hfresh : ∀ n ∈ bK.types.map (·.sig.name), P₀.ρ.coord n = none := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp ht
    exact coord_none_of_not_mem_rows P₀ (bevK.names_fresh _ (primNamesFn_mem_blockRowNames bK synK ⟨s, hs⟩))
  intro r hr v hints hk hu hp
  have hrd := P₀.denotes.reads r hr
  obtain ⟨rc, hnd, _, _, hco, _, _, _, _, hdef, _⟩ := hrd
  obtain ⟨v₀, hvRd, _, _, _⟩ := hdef v hints hk hu hp
  have hgo : ∀ {n m : Nat} {Ξ : LocalTele P₀.ζ r.params.length n m} {φ : Nat → Option (Var n)}
      {t : Term} {e : Expr P₀.ζ r.params.length n},
      Reads P₀.E .all P₀.ρ r.params hnd Ξ φ t e →
      Term.LevelsIn r.params t ∧ t.NoConstInCV (bK.types.map (·.sig.name)) ∧
      (φ = (fun _ => none) → ∀ z, t.toOpen.freeIn z = false) := by
    intro n m Ξ φ t e hr; induction hr with
    | bound _ | natLit _ | strLit _ => exact ⟨trivial, trivial, fun _ _ => rfl⟩
    | free hφ => exact ⟨trivial, trivial, fun hEq _ => by rw [hEq] at hφ; cases hφ⟩
    | sort hl => exact ⟨ulevel_denotes_paramsIn_cv hl, trivial, fun _ _ => rfl⟩
    | @const _ _ _ _ nm us ls _ hls hhd =>
      refine ⟨fun u hu => ?_, fun hmem => ?_, fun _ _ => rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        have hlen := hls.length_eq
        exact ulevel_denotes_paramsIn_cv ((List.forall₂_iff_get.mp hls).2 i hi (by omega))
      · simp only [Roles.head, Bind.bind, Option.bind_eq_some_iff] at hhd
        obtain ⟨_, hco', _⟩ := hhd
        rw [hfresh nm hmem] at hco'; cases hco'
    | app _ _ ih1 ih2 =>
      exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2.1, ih2.2.1⟩, fun h z => by
        simp [Term.toOpen, OpenTermH.freeIn, ih1.2.2 h z, ih2.2.2 h z]⟩
    | @lam _ _ _ φ' _ _ _ _ _ _ ih1 ih2 | @pi _ _ _ φ' _ _ _ _ _ _ ih1 ih2 =>
      exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2.1, ih2.2.1⟩, fun h z => by
        have hl : liftFree φ' = (fun _ => none) := by subst h; funext x; simp [liftFree]
        simp [Term.toOpen, OpenTermH.freeIn, ih1.2.2 h z, ih2.2.2 hl z]⟩
    | @letE _ _ _ φ' _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
      exact ⟨⟨ih1.1, ih2.1, ih3.1⟩, ⟨ih1.2.1, ih2.2.1, ih3.2.1⟩, fun h z => by
        have hl : liftFree φ' = (fun _ => none) := by subst h; funext x; simp [liftFree]
        simp [Term.toOpen, OpenTermH.freeIn, ih1.2.2 h z, ih2.2.2 h z, ih3.2.2 hl z]⟩
    | proj _ _ _ _ _ _ _ _ _ ih => exact ⟨ih.1, ih.2.1, fun h z => ih.2.2 h z⟩
  have hinv := hgo hvRd
  exact ⟨(fun hmem => by rw [hfresh r.name hmem] at hco; cases hco), hnd, hinv.1, hinv.2.2 rfl, hinv.2.1⟩

private theorem openTerm_close_eq_of_noPriv {priv₁ priv₂ : Nat → Name} :
    ∀ {t : OpenTerm}, OpenTerm.NoPriv t → OpenTerm.close priv₁ t = OpenTerm.close priv₂ t
  | .bound _, _ | .free _, _ | .sort _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .const (.name _) _, _ => rfl
  | .const (.priv _) _, h => False.elim h
  | .app _ _, ⟨h1, h2⟩ => congrArg₂ Term.app (openTerm_close_eq_of_noPriv h1) (openTerm_close_eq_of_noPriv h2)
  | .lam _ _, ⟨h1, h2⟩ => congrArg₂ Term.lam (openTerm_close_eq_of_noPriv h1) (openTerm_close_eq_of_noPriv h2)
  | .pi _ _, ⟨h1, h2⟩ => congrArg₂ Term.pi (openTerm_close_eq_of_noPriv h1) (openTerm_close_eq_of_noPriv h2)
  | .letE _ _ _, ⟨h1, h2, h3⟩ => by
    unfold OpenTerm.close
    rw [openTerm_close_eq_of_noPriv h1, openTerm_close_eq_of_noPriv h2, openTerm_close_eq_of_noPriv h3]
  | .proj (.name _) _ _, h => congrArg (Term.proj _ _) (openTerm_close_eq_of_noPriv h)
  | .proj (.priv _) _ _, h => False.elim h

private theorem dexpr_peelPis_levelsIn_cv {ps : List Name} {priv : Nat → Name} :
    ∀ (k : Nat) {d d' : DExpr SessionHead},
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen d)) →
      DExpr.peelPis k d = some d' →
      Term.LevelsIn ps (OpenTerm.close priv (dexprToOpen d'))
  | 0, _, _, h, hp => by simp only [DExpr.peelPis, Option.some.injEq] at hp; subst hp; exact h
  | k + 1, .pi _ B, _, h, hp => dexpr_peelPis_levelsIn_cv k h.2 hp
  | _ + 1, .bound _, _, _, hp | _ + 1, .sort _, _, _, hp | _ + 1, .const _ _, _, _, hp
  | _ + 1, .app _ _, _, _, hp | _ + 1, .lam _ _, _, _, hp | _ + 1, .letE _ _ _, _, _, hp
  | _ + 1, .proj _ _ _, _, _, hp | _ + 1, .natLit _, _, _, hp | _ + 1, .strLit _, _, _, hp => by
    simp [DExpr.peelPis] at hp

private theorem specCtorBody_levelsIn_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (inst : Installed P (bev.entry a).η)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let s_K : Fin inst.b.types.length := (bev.entry a).sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
    let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst (bev.entry a).sort)
    ∃ hspecLen : c_K.val < (syn.registry[a]).specializedCtorBodies.length,
      Term.LevelsIn syn.universes
        (OpenTerm.close bev.priv (dexprToOpen ((syn.registry[a]).specializedCtorBodies[c_K.val]'hspecLen))) := by
  dsimp only
  let s_K : Fin inst.b.types.length := (bev.entry a).sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
  let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst (bev.entry a).sort)
  have hlink := entry_installed_ctor_link hlay bev a inst
  have hspecLenEq := hlink.2.2.1
  have hct := hlink.2.2.2 c
  dsimp only at hct
  have hspecLen : c_K.val < (syn.registry[a]).specializedCtorBodies.length := by
    simp only [Fin.getElem_fin]; rw [hspecLenEq]; exact c_K.isLt
  obtain ⟨seed_K, copied, _, _, _, _, hseedK_bind, hcopy_seed, hspecEq, _, _, _, _⟩ := hct
  have hrootEq : inst.syn.pubRoot s_K c_K = ((inst.b.types[s_K]).ctors[c_K]).sig.type :=
    inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s_K c_K
  have hrootLvl : Term.LevelsIn inst.syn.universes ((inst.b.types[s_K]).ctors[c_K]).sig.type := by
    rw [← hrootEq]; exact reads_levelsIn_cv (inst.bev.reads.1.2.2.1 s_K c_K).1
  have hseedLvl : Term.LevelsIn inst.syn.universes (OpenTerm.close bev.priv (dexprToOpen seed_K)) := by
    cases hto : OpenTerm.toClosedDExpr ((inst.b.types[s_K.val]'s_K.isLt).ctors[c_K.val]'c_K.isLt).sig.type.toOpen with
    | none => rw [hto] at hseedK_bind; cases hseedK_bind
    | some droot =>
      rw [hto, Option.bind_some] at hseedK_bind
      have hdrootEq : OpenTerm.close bev.priv (dexprToOpen droot) = ((inst.b.types[s_K]).ctors[c_K]).sig.type := by
        unfold dexprToOpen
        rw [openTerm_ofDExpr_toClosedDExpr hto]
        have hgo : ∀ (t : Term), OpenTerm.close bev.priv t.toOpen = t := by
          intro t; induction t with
          | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
          | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => simp [Term.toOpen, OpenTerm.close, ih1, ih2]
          | letE _ _ _ ih1 ih2 ih3 => simp [Term.toOpen, OpenTerm.close, ih1, ih2, ih3]
          | proj _ _ _ ih => simp [Term.toOpen, OpenTerm.close, SessionHead.close, ih]
        exact hgo _
      exact dexpr_peelPis_levelsIn_cv inst.b.params (by rwa [hdrootEq]) hseedK_bind
  have hlsLvl : ∀ u ∈ (syn.registry[a]).key.rawLevels, ULevel.ParamsIn syn.universes (ULevel.ofRaw u) := by
    intro u hu
    obtain ⟨husLen, husDen⟩ := (bev.reads.2.2.2.2.2.1 a).2.1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hi' : i < (bev.entry a).J.nlevels := by simp only [List.length_map] at husLen; omega
    have hden := husDen ⟨i, hi'⟩
    simpa [List.getElem_map] using ulevel_denotes_paramsIn_cv hden
  have hcopiedLvl : Term.LevelsIn syn.universes (OpenTerm.close bev.priv (dexprToOpen copied)) :=
    dexpr_copyLevels_levelsIn_cv hlsLvl hseedLvl hcopy_seed
  have habsLvl : ∀ p ∈ (syn.registry[a]).key.abstractedParams,
      Term.LevelsIn syn.universes (OpenTerm.close bev.priv (dexprToOpen p)) := by
    intro p hp
    obtain ⟨hargsLen, hargsRd⟩ := (bev.reads.2.2.2.2.2.1 a).2.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < (bev.entry a).J.nparams := by simp only [List.length_map] at hargsLen; omega
    simpa [dexprToOpen, List.getElem_map] using reads_levelsIn_cv (hargsRd ⟨i, hi'⟩).1
  refine ⟨hspecLen, ?_⟩
  simp only [Fin.getElem_fin]
  rw [hspecEq]
  exact dexpr_instTerms_levelsIn_cv habsLvl copied 0 hcopiedLvl

private theorem noPriv_of_bindRaw_cv {isLam : Bool} :
    ∀ {bs : List OpenBinderT} {t : OpenTerm},
      OpenTerm.NoPriv (OpenTermH.bindRaw isLam bs t) →
      (∀ p ∈ bs, OpenTerm.NoPriv p.2) ∧ OpenTerm.NoPriv t
  | [], _, h => ⟨(fun _ hm => by cases hm), h⟩
  | (i, A) :: rest, t, h => by
    have hA : OpenTerm.NoPriv A := by cases isLam <;> exact h.1
    have hB : OpenTerm.NoPriv ((OpenTermH.bindRaw isLam rest t).abstractAt i 0) := by cases isLam <;> exact h.2
    have hnp_abs : ∀ (x : OpenTerm) (d : Nat), OpenTerm.NoPriv (x.abstractAt i d) → OpenTerm.NoPriv x := by
      intro x; induction x with
      | bound _ | free _ | sort _ | natLit _ | strLit _ => intro _ _; trivial
      | const hd _ => intro _ hx; cases hd <;> exact hx
      | app _ _ ih1 ih2 => intro d hx; exact ⟨ih1 d hx.1, ih2 d hx.2⟩
      | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => intro d hx; exact ⟨ih1 d hx.1, ih2 (d + 1) hx.2⟩
      | letE _ _ _ ih1 ih2 ih3 => intro d hx; exact ⟨ih1 d hx.1, ih2 d hx.2.1, ih3 (d + 1) hx.2.2⟩
      | proj hd _ _ ih =>
        cases hd with
        | name _ => intro d hx; exact ih d hx
        | priv _ => intro d hx; exact False.elim hx
    obtain ⟨hrest, ht⟩ := noPriv_of_bindRaw_cv (isLam := isLam) (hnp_abs _ 0 hB)
    exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun hEq => hEq ▸ hA) (hrest p), ht⟩

private theorem localTeleMap_ofCtx_cv {ζ₁ ζ₂ : Sigs} {ℓ n : Nat} (pre : Sigs.Prefix ζ₁ ζ₂)
    (Γ : Ctx ζ₁ ℓ 0 n) :
    localTeleMap pre (LocalTele.ofCtx Γ) = LocalTele.ofCtx (Γ.map pre) := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih =>
    change (localTeleMap pre (LocalTele.ofCtx _)).snocVar _ = (LocalTele.ofCtx _).snocVar _
    rw [ih]

private theorem openTerm_closedAt_of_close_cv (priv : Nat → Name) :
    ∀ {t : OpenTerm} {d : Nat}, (OpenTerm.close priv t).ClosedAt d → t.ClosedAt d
  | .bound _, _, h | .free _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => h
  | .app f a, _, ⟨h1, h2⟩ => ⟨openTerm_closedAt_of_close_cv priv (t := f) h1, openTerm_closedAt_of_close_cv priv (t := a) h2⟩
  | .lam A B, _, ⟨h1, h2⟩ => ⟨openTerm_closedAt_of_close_cv priv (t := A) h1, openTerm_closedAt_of_close_cv priv (t := B) h2⟩
  | .pi A B, _, ⟨h1, h2⟩ => ⟨openTerm_closedAt_of_close_cv priv (t := A) h1, openTerm_closedAt_of_close_cv priv (t := B) h2⟩
  | .letE A v B, _, ⟨h1, h2, h3⟩ =>
    ⟨openTerm_closedAt_of_close_cv priv (t := A) h1, openTerm_closedAt_of_close_cv priv (t := v) h2,
      openTerm_closedAt_of_close_cv priv (t := B) h3⟩
  | .proj (.name _) _ s, _, h => openTerm_closedAt_of_close_cv priv (t := s) h
  | .proj (.priv _) _ s, _, h => openTerm_closedAt_of_close_cv priv (t := s) h

private theorem openTerm_lvlMapEq_closedAt_cv :
    ∀ {x y : OpenTerm} {d : Nat}, OpenTermH.LvlMapEq x y → x.ClosedAt d → y.ClosedAt d
  | _, _, _, .bound, h => h
  | _, _, _, .free, h | _, _, _, .sort _, h | _, _, _, .const _, h
  | _, _, _, .natLit, h | _, _, _, .strLit, h => h
  | _, _, _, .app h1 h2, ⟨c1, c2⟩ => ⟨openTerm_lvlMapEq_closedAt_cv h1 c1, openTerm_lvlMapEq_closedAt_cv h2 c2⟩
  | _, _, _, .lam h1 h2, ⟨c1, c2⟩ => ⟨openTerm_lvlMapEq_closedAt_cv h1 c1, openTerm_lvlMapEq_closedAt_cv h2 c2⟩
  | _, _, _, .pi h1 h2, ⟨c1, c2⟩ => ⟨openTerm_lvlMapEq_closedAt_cv h1 c1, openTerm_lvlMapEq_closedAt_cv h2 c2⟩
  | _, _, _, .letE h1 h2 h3, ⟨c1, c2, c3⟩ =>
    ⟨openTerm_lvlMapEq_closedAt_cv h1 c1, openTerm_lvlMapEq_closedAt_cv h2 c2, openTerm_lvlMapEq_closedAt_cv h3 c3⟩
  | _, _, _, .proj (s := s) (s' := s') h1, c1 => openTerm_lvlMapEq_closedAt_cv (x := s) (y := s') h1 c1

private theorem exposeStepCanon_closedAt_cv {rows₀ : List Row}
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false → v.toOpen.ClosedAt 0)
    {x y : OpenTerm} (hstep : ExposeStepCanon rows₀ x y) (hx : x.ClosedAt 0) : y.ClosedAt 0 := by
  have ⟨h1, h2⟩ := openTermH_closedAt_spine hx
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨n, us, rest, r, v, hints, hsp, hr, _, hkind, hun, hpa, _, rfl⟩
  · rw [hsp] at h1 h2
    exact openTermH_closedAt_apps (openTermH_closedAt_substOne (h2 v (List.mem_cons_self ..)) h1.2)
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
  · rw [hsp] at h1 h2
    exact openTermH_closedAt_apps (openTermH_closedAt_substOne h1.2.1 h1.2.2) h2
  · rw [hsp] at h1 h2
    exact openTermH_closedAt_apps (openTermH_closedAt_substLevels (hrows r hr v hints hkind hun hpa)) h2

private theorem unannotatesT_closedAt_cv {unary binary : List Name} {x y : OpenTerm}
    (hu : UnannotatesT unary binary x y) (hx : x.ClosedAt 0) : y.ClosedAt 0 := by
  induction hu with
  | done _ => exact hx
  | @strip x₁ x₂ _ hga _ ih =>
    apply ih
    have hsp := (openTermH_closedAt_spine hx).2
    have hmem : x₂ ∈ x₁.spine.2 := by
      unfold OpenTerm.gadgetArg at hga
      split at hga
      · rename_i heq; rw [heq]; split at hga <;> simp_all
      · rename_i heq; rw [heq]; split at hga <;> simp_all
      · cases hga
    exact hsp x₂ hmem

private theorem canonWalk_closedAt_cv {rows₀ : List Row} {unary binary : List Name}
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false → v.toOpen.ClosedAt 0)
    {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : CanonWalk rows₀ unary binary x bs z) (hx : x.ClosedAt 0) :
    (∀ p ∈ bs, p.2.ClosedAt 0) ∧ z.ClosedAt 0 := by
  induction hw with
  | done => exact ⟨(fun _ hm => by cases hm), hx⟩
  | expose hstep _ ih => exact ih (exposeStepCanon_closedAt_cv hrows hstep hx)
  | @peel A A' B i bs' z hu _ ih =>
    have hA : A'.ClosedAt 0 := unannotatesT_closedAt_cv hu hx.1
    have hB : (B.substOne (.free i) 0).ClosedAt 0 := openTermH_closedAt_substOne (v := .free i) trivial hx.2
    obtain ⟨hbs, hz⟩ := ih hB
    exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun hEq => hEq ▸ hA) (hbs p), hz⟩

private theorem fieldWalkT_clean_cv {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop}
    {unary binary : List Name} {x : OpenTerm} {bs : List OpenBinderT} {z : OpenTerm}
    (hw : FieldWalkT rows₀ Avoid Indep unary binary x bs z) :
    ∀ p ∈ bs, Avoid p.2 ∧ Indep p.2 := by
  induction hw with
  | done => intro _ hm; cases hm
  | expose _ _ ih => exact ih
  | peel _ hA hI _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hA, hI⟩
    · exact ih p hmem

private theorem pred_defRows_closedAt_cv {P₀ : Pred} :
    ∀ r ∈ P₀.rows, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false → v.toOpen.ClosedAt 0 := by
  intro r hr v hints hk hu hp
  obtain ⟨_, _, _, _, _, _, _, _, _, hdef, _⟩ := P₀.denotes.reads r hr
  obtain ⟨_, hvRd, _, _, _⟩ := hdef v hints hk hu hp
  have hcl := reads_closedAt hvRd
  have hgo : ∀ (t : Term) (d : Nat), t.ClosedAt d → t.toOpen.ClosedAt d := by
    intro t; induction t with
    | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ h; exact h
    | app _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 d h1, ih2 d h2⟩
    | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 d h1, ih2 (d + 1) h2⟩
    | letE _ _ _ ih1 ih2 ih3 => intro d ⟨h1, h2, h3⟩; exact ⟨ih1 d h1, ih2 d h2, ih3 (d + 1) h3⟩
    | proj _ _ _ ih => intro d h; exact ih d h
  exact hgo v 0 hcl

private theorem ctx_take_snoc_le_cv {ζ : Sigs} {ℓ a d : Nat} (Δ : Ctx ζ ℓ a (a + d))
    (t : Expr ζ ℓ (a + d)) (k : Nat) (hk : k ≤ d) :
    Ctx.take (d := d + 1) (Δ.snoc t) k (Nat.le_trans hk (Nat.le_succ d)) =
      Ctx.take (d := d) Δ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Ctx.take (d := d + 1) (Δ.snoc t) k _).snoc
        (Ctx.proj (k := d + 1) ⟨k, by omega⟩ (Δ.snoc t)) =
      (Ctx.take (d := d) Δ k _).snoc (Ctx.proj (k := d) ⟨k, hk⟩ Δ)
    rw [ih (by omega)]
    exact congrArg (Tele.snoc _) (Ctx.proj_castSucc Δ t ⟨k, hk⟩)

/-- Build the canonicalized container walk telescope `Δ_s0` and tail `e_tail_s0` from the
`specOpen` telescope `Δ_spec` and tail `e_tail_spec`, transporting each binder across `LvlMapEq`
(to `mid`) and `UnannotatesT` (to `bs_s0`). -/
private theorem specTele_to_canonTele_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {bev : BlockEv P b syn} {uK bK_g : List Name} (hgK : GadgetsOK P.rows uK bK_g)
    {n : Nat} {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n}
    (hΓ : (defAuxEnv P b syn bev)[Γ] ⊢ ok)
    {xs : List Nat}
    {bs_spec bs_s0 : List OpenBinderT} (mids : Fin bs_s0.length → OpenTerm)
    (hlen1 : bs_spec.length = bs_s0.length)
    (hids : ∀ j : Fin bs_s0.length, (bs_spec[j.val]'(by omega)).1 = (bs_s0[j]).1)
    (hspec_cl : ∀ j : Fin bs_spec.length, (bs_spec[j]).2.ClosedAt 0)
    (hlvlM : ∀ j : Fin bs_s0.length,
      OpenTermH.LvlMapEq (bs_spec[j.val]'(by omega)).2 (mids j) ∧
      Term.LevelsIn syn.universes (OpenTerm.close bev.priv (mids j)) ∧
      UnannotatesT uK bK_g (mids j) (bs_s0[j]).2)
    {tail_spec tail_s0 : OpenTerm}
    (htail_lvl : OpenTermH.LvlMapEq tail_spec tail_s0)
    (htail_in : Term.LevelsIn syn.universes (OpenTerm.close bev.priv tail_s0))
    {Δ_spec : Ctx (defAuxSigs P b syn) syn.universes.length n (n + bs_spec.length)}
    {e_tail_spec : Expr (defAuxSigs P b syn) syn.universes.length (n + bs_spec.length)}
    {u_tail : Level syn.universes.length}
    (hΓ_spec : (defAuxEnv P b syn bev)[Γ ++ Δ_spec] ⊢ ok)
    (hspec_doms : ∀ j : Fin bs_spec.length,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (.ofCtx (Γ ++ Δ_spec.take j.val (Nat.le_of_lt j.isLt)))
        (localMapT (xs ++ (bs_spec.take j.val).map Prod.fst) (n + j.val))
        (OpenTerm.close bev.priv (bs_spec[j]).2) (Δ_spec.proj j))
    (hspec_tail : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup (.ofCtx (Γ ++ Δ_spec))
        (localMapT (xs ++ bs_spec.map Prod.fst) (n + bs_spec.length))
        (OpenTerm.close bev.priv tail_spec) e_tail_spec)
    (htail_ty : (defAuxEnv P b syn bev)[Γ ++ Δ_spec] ⊢ e_tail_spec : .sort u_tail) :
    ∃ (Δ_s0 : Ctx (defAuxSigs P b syn) syn.universes.length n (n + bs_s0.length))
      (e_tail_s0 : Expr (defAuxSigs P b syn) syn.universes.length (n + bs_s0.length)),
      ((defAuxEnv P b syn bev)[Γ ++ Δ_s0] ⊢ ok) ∧
      ((defAuxEnv P b syn bev)[Γ ++ Δ_s0] ⊢ e_tail_s0 : .sort u_tail) ∧
      (∀ j : Fin bs_s0.length,
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ ++ Δ_s0.take j.val (Nat.le_of_lt j.isLt)))
          (localMapT (xs ++ (bs_s0.take j.val).map Prod.fst) (n + j.val))
          (OpenTerm.close bev.priv (bs_s0[j]).2) (Δ_s0.proj j)) ∧
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (.ofCtx (Γ ++ Δ_s0))
        (localMapT (xs ++ bs_s0.map Prod.fst) (n + bs_s0.length))
        (OpenTerm.close bev.priv tail_s0) e_tail_s0 ∧
      ((defAuxEnv P b syn bev)[Γ] ⊢ Ctx.pi e_tail_spec Δ_spec ≡ Ctx.pi e_tail_s0 Δ_s0 typ) := by
  let E := defAuxEnv P b syn bev
  let ρ := defAuxRoles P b syn bev
  have hE : EnvWF E := defAuxEnv_envWF (bev := bev) hlay
  have hdefs : DefRowsRead E ρ P.rows := defAuxEnv_defRowsRead (bev := bev)
  have hmapIds : ∀ (k : Nat) (hk : k ≤ bs_s0.length),
      (bs_spec.take k).map Prod.fst = (bs_s0.take k).map Prod.fst := by
    intro k hk
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take]; omega
    · intro i hi1 hi2
      simp only [List.length_map, List.length_take] at hi1 hi2
      simp only [List.getElem_map, List.getElem_take]
      exact hids ⟨i, by omega⟩
  have hgo : ∀ (k : Nat) (hk : k ≤ bs_s0.length),
      ∃ (Δ_k : Ctx (defAuxSigs P b syn) syn.universes.length n (n + k)),
        (E[Γ ++ Δ_k] ⊢ ok) ∧
        CtxEquiv E (Γ ++ Δ_spec.take k (by omega)) (Γ ++ Δ_k) ∧
        (∀ j : Fin k,
          Reads E .all ρ syn.universes bev.universes_nodup
            (.ofCtx (Γ ++ Δ_k.take j.val (Nat.le_of_lt j.isLt)))
            (localMapT (xs ++ (bs_s0.take j.val).map Prod.fst) (n + j.val))
            (OpenTerm.close bev.priv (bs_s0[j.val]'(by omega)).2) (Δ_k.proj j)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨.nil, hΓ, ?_, fun j => Fin.elim0 j⟩
      simpa [Ctx.take_zero] using ctxEquiv_refl hΓ
    | succ k' ih =>
      intro hk
      obtain ⟨Δ_k', hΓk', heq_k', hdoms_k'⟩ := ih (Nat.le_of_succ_le hk)
      let jSpec : Fin bs_spec.length := ⟨k', by omega⟩
      let jS0 : Fin bs_s0.length := ⟨k', hk⟩
      have hΓspec_k' : E[Γ ++ Δ_spec.take k' (by omega)] ⊢ ok :=
        ctx_wf_take_cv hΓ_spec k' (by omega)
      obtain ⟨u_k, hty_spec_k⟩ := ctx_wf_proj_ty_cv hΓ_spec jSpec
      have hr_spec_k := hspec_doms jSpec
      rw [hmapIds k' (Nat.le_of_succ_le hk)] at hr_spec_k
      have hr_in_k' : Reads E .all ρ syn.universes bev.universes_nodup
          (.ofCtx (Γ ++ Δ_k')) (localMapT (xs ++ (bs_s0.take k').map Prod.fst) (n + k'))
          (OpenTerm.close bev.priv (bs_spec[k']'(by omega)).2) (Δ_spec.proj jSpec) :=
        reads_ctxEquiv hE bev.universes_nodup
          (by rw [localTele_ofCtx_toCtx]; exact hΓspec_k')
          (by rw [localTele_ofCtx_toCtx]; exact hΓk')
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact heq_k')
          (fun v => ⟨_, by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; exact hΓspec_k'.var v⟩)
          hr_spec_k (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_spec_k)
      have hty_in_k' : E[Γ ++ Δ_k'] ⊢ Δ_spec.proj jSpec : .sort u_k := ctxEquiv_toRight heq_k' hty_spec_k
      obtain ⟨hlvl_m, hin_m, hu_m⟩ := hlvlM jS0
      have hr_mid : Reads E .all ρ syn.universes bev.universes_nodup
          (.ofCtx (Γ ++ Δ_k')) (localMapT (xs ++ (bs_s0.take k').map Prod.fst) (n + k'))
          (OpenTerm.close bev.priv (mids jS0)) (Δ_spec.proj jSpec) :=
        reads_lvlMapEq_exists bev.universes_nodup hlvl_m hin_m hr_in_k'
      have hmid_cl : (mids jS0).ClosedAt 0 :=
        openTerm_lvlMapEq_closedAt_cv hlvl_m (hspec_cl jSpec)
      obtain ⟨_, e_bs, hr_bs, hdeq_bs⟩ := reads_unannotates hE hdefs hgK bev.universes_nodup
        (by rw [localTele_ofCtx_toCtx]; exact hΓk') hmid_cl hu_m hr_mid
        (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_in_k')
      simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hdeq_bs
      have hΓ_succ : E[(Γ ++ Δ_k').snoc e_bs] ⊢ ok := hΓk'.snoc ⟨u_k, hdeq_bs.right⟩
      have heq_succ : CtxEquiv E (Γ ++ Δ_spec.take (k' + 1) (by omega)) (Γ ++ Δ_k'.snoc e_bs) := by
        rw [Ctx.take_succ]
        exact CtxEquiv.snoc heq_k' (Relation.TransGen.single ⟨u_k, ctxEquiv_toLeft heq_k' hdeq_bs⟩)
      refine ⟨Δ_k'.snoc e_bs, hΓ_succ, heq_succ, fun j => ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · have htake : (Δ_k'.snoc e_bs).take k' (Nat.le_succ k') = Δ_k' := by
          rw [ctx_take_snoc_le_cv Δ_k' e_bs k' (Nat.le_refl _), Ctx.take_full]
        have hproj : (Δ_k'.snoc e_bs).proj (Fin.last k') = e_bs := Ctx.proj_last _ _
        simpa [htake, hproj] using hr_bs
      · intro j'
        have htake : (Δ_k'.snoc e_bs).take j'.val (Nat.le_of_lt j'.castSucc.isLt) =
            Δ_k'.take j'.val (Nat.le_of_lt j'.isLt) :=
          ctx_take_snoc_le_cv Δ_k' e_bs j'.val (Nat.le_of_lt j'.isLt)
        have hproj : (Δ_k'.snoc e_bs).proj j'.castSucc = Δ_k'.proj j' := Ctx.proj_castSucc _ _ _
        simpa [htake, hproj] using hdoms_k' j'
  obtain ⟨Δ_s0, hΓs0, heq_s0, hdoms_s0⟩ := hgo bs_s0.length (Nat.le_refl _)
  have hcastCtx : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D₁ : Ctx (defAuxSigs P b syn) syn.universes.length n (n + m₁))
      (D₂ : Ctx (defAuxSigs P b syn) syn.universes.length n (n + m₂))
      (eT : Expr (defAuxSigs P b syn) syn.universes.length (n + m₁)),
      (E[Γ ++ D₁] ⊢ ok) → (E[Γ ++ D₂] ⊢ ok) →
      CtxEquiv E (Γ ++ D₁.take m₂ (by omega)) (Γ ++ D₂) →
      Reads E .all ρ syn.universes bev.universes_nodup (.ofCtx (Γ ++ D₁))
        (localMapT (xs ++ bs_spec.map Prod.fst) (n + m₁))
        (OpenTerm.close bev.priv tail_spec) eT →
      (E[Γ ++ D₁] ⊢ eT : .sort u_tail) →
      ∃ eT' : Expr (defAuxSigs P b syn) syn.universes.length (n + m₂),
        (E[Γ ++ D₂] ⊢ eT' : .sort u_tail) ∧
        Reads E .all ρ syn.universes bev.universes_nodup (.ofCtx (Γ ++ D₂))
          (localMapT (xs ++ bs_s0.map Prod.fst) (n + m₂)) (OpenTerm.close bev.priv tail_s0) eT' ∧
        (E[Γ] ⊢ Ctx.pi eT D₁ ≡ Ctx.pi eT' D₂ typ) := by
    intro m₁ m₂ hm D₁ D₂ eT h1 h2 heq hrT htyT
    subst hm
    rw [Ctx.take_full] at heq
    have hmapFull : bs_spec.map Prod.fst = bs_s0.map Prod.fst := by
      have h := hmapIds bs_s0.length (Nat.le_refl _)
      rw [← hlen1, List.take_length] at h
      rw [hlen1, List.take_length] at h
      exact h
    rw [hmapFull] at hrT
    have hrT' : Reads E .all ρ syn.universes bev.universes_nodup (.ofCtx (Γ ++ D₂))
        (localMapT (xs ++ bs_s0.map Prod.fst) (n + m₁))
        (OpenTerm.close bev.priv tail_spec) eT :=
      reads_ctxEquiv hE bev.universes_nodup
        (by rw [localTele_ofCtx_toCtx]; exact h1)
        (by rw [localTele_ofCtx_toCtx]; exact h2)
        (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact heq)
        (fun v => ⟨_, by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; exact h1.var v⟩)
        hrT (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact htyT)
    have hr_s0 := reads_lvlMapEq_exists bev.universes_nodup htail_lvl htail_in hrT'
    have hty_s0 : E[Γ ++ D₂] ⊢ eT : .sort u_tail := ctxEquiv_toRight heq htyT
    have hpiEq := ctx_pi_typeEq_ctxEquiv_cv h1 h2 heq (Relation.TransGen.single ⟨u_tail, htyT⟩)
    exact ⟨eT, hty_s0, hr_s0, hpiEq⟩
  obtain ⟨e_tail_s0, hty_s0, hr_tail_s0, hpiEq⟩ :=
    hcastCtx hlen1 Δ_spec Δ_s0 e_tail_spec hΓ_spec hΓs0 heq_s0 hspec_tail htail_ty
  exact ⟨Δ_s0, e_tail_s0, hΓs0, hty_s0, hdoms_s0, hr_tail_s0, hpiEq⟩

private theorem openTerm_lvlMapEq_bindRaw_cv {isLam : Bool} :
    ∀ {bs₁ bs₂ : List OpenBinderT} {t₁ t₂ : OpenTerm},
      List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) bs₁ bs₂ →
      OpenTermH.LvlMapEq t₁ t₂ →
      OpenTermH.LvlMapEq (OpenTermH.bindRaw isLam bs₁ t₁) (OpenTermH.bindRaw isLam bs₂ t₂)
  | [], [], _, _, .nil, ht => ht
  | (i₁, A₁) :: rest₁, (i₂, A₂) :: rest₂, _, _, .cons ⟨hi, hA⟩ hrest, ht => by
    subst hi
    have hbody := openTerm_lvlMapEq_bindRaw_cv (isLam := isLam) hrest ht
    have habs : ∀ (d : Nat) {x y : OpenTerm}, OpenTermH.LvlMapEq x y →
        OpenTermH.LvlMapEq (x.abstractAt i₁ d) (y.abstractAt i₁ d) := by
      intro d x y h; induction h generalizing d with
      | bound | natLit | strLit => constructor
      | sort h | const h => constructor; exact h
      | free =>
        unfold OpenTermH.abstractAt OpenTermH.mapVars
        split <;> constructor
      | app _ _ ih1 ih2 => exact .app (ih1 d) (ih2 d)
      | lam _ _ ih1 ih2 => exact .lam (ih1 d) (ih2 (d + 1))
      | pi _ _ ih1 ih2 => exact .pi (ih1 d) (ih2 (d + 1))
      | letE _ _ _ ih1 ih2 ih3 => exact .letE (ih1 d) (ih2 d) (ih3 (d + 1))
      | proj _ ih => exact .proj (ih d)
    cases isLam with
    | false => exact .pi hA (habs 0 hbody)
    | true => exact .lam hA (habs 0 hbody)

private theorem openTerm_levelsIn_bindRaw_cv {ps : List Name} {priv : Nat → Name} {isLam : Bool} :
    ∀ {bs : List OpenBinderT} {t : OpenTerm},
      (∀ p ∈ bs, Term.LevelsIn ps (OpenTerm.close priv p.2)) →
      Term.LevelsIn ps (OpenTerm.close priv t) →
      Term.LevelsIn ps (OpenTerm.close priv (OpenTermH.bindRaw isLam bs t))
  | [], _, _, ht => ht
  | (i, A) :: rest, t, hbs, ht => by
    have hA := hbs (i, A) (List.mem_cons_self ..)
    have hrest := openTerm_levelsIn_bindRaw_cv (isLam := isLam)
      (fun p hp => hbs p (List.mem_cons_of_mem _ hp)) ht
    have habs : ∀ (d : Nat) (x : OpenTerm),
        Term.LevelsIn ps (OpenTerm.close priv x) →
        Term.LevelsIn ps (OpenTerm.close priv (x.abstractAt i d)) := by
      intro d x hx; induction x generalizing d with
      | bound _ | sort _ | const _ _ | natLit _ | strLit _ => exact hx
      | free y => unfold OpenTermH.abstractAt OpenTermH.mapVars; split <;> trivial
      | app _ _ ih1 ih2 => exact ⟨ih1 d hx.1, ih2 d hx.2⟩
      | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1 d hx.1, ih2 (d + 1) hx.2⟩
      | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 d hx.1, ih2 d hx.2.1, ih3 (d + 1) hx.2.2⟩
      | proj _ _ _ ih => exact ih d hx
    cases isLam with
    | false => exact ⟨hA, habs 0 _ hrest⟩
    | true => exact ⟨hA, habs 0 _ hrest⟩

private theorem scopedT_bindRaw_cv {isLam : Bool} :
    ∀ {xs : List Nat} {bs : List OpenBinderT} {t : OpenTerm},
      (∀ (j : Fin bs.length), ScopedT (xs ++ (bs.take j.val).map Prod.fst) (bs[j]).2) →
      ScopedT (xs ++ bs.map Prod.fst) t →
      ScopedT xs (OpenTermH.bindRaw isLam bs t)
  | xs, [], t, _, ht => by simp only [OpenTermH.bindRaw]; simpa using ht
  | xs, (i, A) :: rest, t, hbs, ht => by
    have hA : ScopedT xs A := by simpa using hbs ⟨0, Nat.zero_lt_succ _⟩
    have hrest : ScopedT (xs ++ [i]) (OpenTermH.bindRaw isLam rest t) := by
      apply scopedT_bindRaw_cv (isLam := isLam)
      · intro j
        have h := hbs j.succ
        simpa [List.append_assoc] using h
      · simpa [List.append_assoc] using ht
    have habs : ∀ (d : Nat) {x : OpenTerm}, ScopedT (xs ++ [i]) x → ScopedT xs (x.abstractAt i d) := by
      intro d x hx; induction x generalizing d with
      | bound _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
      | free y =>
        unfold OpenTermH.abstractAt OpenTermH.mapVars
        by_cases hy : y = i
        · simp [hy, ScopedT]
        · simp only [hy, ↓reduceIte, ScopedT]
          rcases List.mem_append.mp hx with h1 | h2
          · exact h1
          · exact absurd (List.mem_singleton.mp h2) hy
      | app _ _ ih1 ih2 => exact ⟨ih1 d hx.1, ih2 d hx.2⟩
      | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1 d hx.1, ih2 (d + 1) hx.2⟩
      | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 d hx.1, ih2 d hx.2.1, ih3 (d + 1) hx.2.2⟩
      | proj _ _ _ ih => exact ih d hx
    cases isLam with
    | false => exact ⟨hA, habs 0 hrest⟩
    | true => exact ⟨hA, habs 0 hrest⟩

private theorem scopedT_of_freeIn_cv {xs : List Nat} {t : OpenTerm}
    (h : ∀ y, t.freeIn y = true → y ∈ xs) : ScopedT xs t := by
  induction t with
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | free y => exact h y (by simp [OpenTermH.freeIn])
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    exact ⟨ih1 fun y hy => h y (by simp [OpenTermH.freeIn, hy]),
           ih2 fun y hy => h y (by simp [OpenTermH.freeIn, hy])⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1 fun y hy => h y (by simp [OpenTermH.freeIn, hy]),
           ih2 fun y hy => h y (by simp [OpenTermH.freeIn, hy]),
           ih3 fun y hy => h y (by simp [OpenTermH.freeIn, hy])⟩
  | proj _ _ _ ih => exact ih fun y hy => h y (by simp [OpenTermH.freeIn, hy])

private theorem freeIn_of_scopedT_cv {xs : List Nat} {t : OpenTerm}
    (h : ScopedT xs t) : ∀ y, t.freeIn y = true → y ∈ xs := by
  induction t with
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ hy; cases hy
  | free y => intro z hz; simp only [OpenTermH.freeIn, beq_iff_eq] at hz; subst hz; exact h
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    intro z hz
    rcases Bool.or_eq_true_iff.mp hz with h1 | h2
    · exact ih1 h.1 z h1
    · exact ih2 h.2 z h2
  | letE _ _ _ ih1 ih2 ih3 =>
    intro z hz
    rcases Bool.or_eq_true_iff.mp hz with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact ih1 h.1 z h1
      · exact ih2 h.2.1 z h2
    · exact ih3 h.2.2 z h3
  | proj _ _ _ ih => exact ih h

private theorem reads_scopedT_cv {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {xs : List Nat} {n m : Nat}
    {Ξ : LocalTele ζ ps.length n m} {t : OpenTerm} {e : Expr ζ ps.length n}
    (hr : Reads E R ρ ps hnd Ξ (localMapT xs n) (OpenTerm.close priv t) e) :
    ScopedT xs t := by
  have hgo : ∀ {n' m' : Nat} {Ξ' : LocalTele ζ ps.length n' m'} {φ : Nat → Option (Var n')}
      {u : OpenTerm} {e' : Expr ζ ps.length n'},
      (∀ y, φ y ≠ none → y ∈ xs) →
      Reads E R ρ ps hnd Ξ' φ (OpenTerm.close priv u) e' →
      ScopedT xs u := by
    intro n' m' Ξ' φ u e' hφ hr'
    generalize hcu : OpenTerm.close priv u = cu at hr'
    induction hr' generalizing u with
    | bound _ | sort _ | const _ _ | natLit _ | strLit _ =>
      cases u <;> (simp [OpenTerm.close] at hcu; try trivial)
    | @free _ _ _ φ' x _ hsome =>
      cases u with
      | free y =>
        simp only [OpenTerm.close, Term.free.injEq] at hcu; subst hcu
        exact hφ y (by rw [hsome]; simp)
      | _ => simp [OpenTerm.close] at hcu
    | app _ _ ih1 ih2 =>
      cases u with
      | app f a =>
        simp only [OpenTerm.close, Term.app.injEq] at hcu
        exact ⟨ih1 hφ hcu.1, ih2 hφ hcu.2⟩
      | _ => simp [OpenTerm.close] at hcu
    | lam _ _ ih1 ih2 =>
      cases u with
      | lam A B =>
        simp only [OpenTerm.close, Term.lam.injEq] at hcu
        exact ⟨ih1 hφ hcu.1, ih2 (fun y hy => hφ y (by intro h0; simp [liftFree, h0] at hy)) hcu.2⟩
      | _ => simp [OpenTerm.close] at hcu
    | pi _ _ ih1 ih2 =>
      cases u with
      | pi A B =>
        simp only [OpenTerm.close, Term.pi.injEq] at hcu
        exact ⟨ih1 hφ hcu.1, ih2 (fun y hy => hφ y (by intro h0; simp [liftFree, h0] at hy)) hcu.2⟩
      | _ => simp [OpenTerm.close] at hcu
    | letE _ _ _ ih1 ih2 ih3 =>
      cases u with
      | letE A v B =>
        simp only [OpenTerm.close, Term.letE.injEq] at hcu
        exact ⟨ih1 hφ hcu.1, ih2 hφ hcu.2.1,
          ih3 (fun y hy => hφ y (by intro h0; simp [liftFree, h0] at hy)) hcu.2.2⟩
      | _ => simp [OpenTerm.close] at hcu
    | proj _ _ _ _ _ _ _ _ _ ih =>
      cases u with
      | proj o _ s =>
        cases o
        · simp only [OpenTerm.close, Term.proj.injEq] at hcu; exact ih (u := s) hφ hcu.2.2
        · simp only [OpenTerm.close, Term.proj.injEq] at hcu; exact ih (u := s) hφ hcu.2.2
      | _ => simp [OpenTerm.close] at hcu
  refine hgo (fun y hy => ?_) hr
  unfold localMapT at hy
  cases hidx : xs.idxOf? y with
  | none => simp [hidx] at hy
  | some i => exact List.idxOf?_eq_some_iff.mp hidx |>.2.1 ▸ List.getElem_mem (List.idxOf?_eq_some_iff.mp hidx).1

/-- Unpacked container ordinary-field reading in `P.E`: lifts `reads_collapse_ord` from `inst.P₀`
to `P.E`, aligning `ordCtx` with `((P.E.get (bev.entry a).η).block.ctors ...).ordinaryTeleAux` and
the collapsed field expression with `((P.E.get (bev.entry a).η).block.ctors ...).ordinary f |>.type`. -/
private theorem installed_ord_reads_P_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (inst : Installed P (bev.entry a).η)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    let e := bev.entry a
    let s_K : Fin inst.b.types.length := e.sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
    let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst e.sort)
    let c_K_out : Fin (ctorsOfT inst.syn.outss s_K.val) := c_K.cast (inst.bev.dims_prim_ctors s_K)
    let jK := Fin.castAdd inst.syn.registry.length s_K
    let fields_K := inst.syn.fields jK c_K_out
    let g_val := (wr bev a c f).val
    ∃ (hgK : g_val < fields_K.length) (hkl : inst.syn.universes.length = e.J.nlevels)
      (hordLen : (ordIdsBefore inst.bev jK c_K_out g_val).length = f.val),
      let gK : Fin fields_K.length := ⟨g_val, hgK⟩
      let args_K := inst.syn.args jK c_K_out gK
      let tail_K := inst.syn.tails jK c_K_out gK
      let t_K := OpenTermH.bindRaw false args_K tail_K
      let ordIds_K := ordIdsBefore inst.bev jK c_K_out g_val
      (∀ i : Fin f.val, ∃ hi_lt : (wr bev a c (i.castLE (Nat.le_of_lt f.isLt))).val < fields_K.length,
        ordIds_K[i.val]'(by dsimp [ordIds_K]; omega) = (fields_K[(wr bev a c (i.castLE (Nat.le_of_lt f.isLt))).val]'hi_lt).1) ∧
      (inst.syn.P.map Prod.fst ++ ordIds_K).Nodup ∧
      t_K.ClosedAt 0 ∧ ScopedT (inst.syn.P.map Prod.fst ++ ordIds_K) t_K ∧
      (∀ p ∈ args_K, OpenTerm.NoPriv p.2) ∧ OpenTerm.NoPriv tail_K ∧
      Reads P.E .all P.ρ inst.syn.universes inst.bev.universes_nodup
        (LocalTele.ofCtx (hkl ▸ ((P.E.get e.η).block.params ++
          ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt))))
        (localMapT (inst.syn.P.map Prod.fst ++ ordIds_K) (e.J.nparams + f.val))
        (OpenTerm.close bev.priv t_K)
        (hkl ▸ (((P.E.get e.η).block.ctors e.sort c).ordinary f).type) ∧
      (∃ u_f, P.E[hkl ▸ ((P.E.get e.η).block.params ++
        ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt))] ⊢
        (hkl ▸ (((P.E.get e.η).block.ctors e.sort c).ordinary f).type) : .sort u_f) := by
  rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
  have hgo : ∀ {ι : IndSig} (hJ : blockSig P₀ bK synK bevK = ι)
      (η : Head P.ζ (.inductive ι)) (hη : hJ ▸ (Head.here.map extK.sigs) = η)
      (dec : IndBlockDecor P.E η) (hdec : P.ρ.indDecor η = some dec)
      (s : Fin ι.nsorts) (c' : Fin (ι.nctors s)) (f' : Fin (ι.ctors s c').nfields),
      let s_K : Fin bK.types.length := s.cast (congrArg IndSig.nsorts hJ.symm)
      let c_K : Fin (bK.types[s_K]).ctors.length := c'.cast (by subst hJ; rfl)
      let c_K_out : Fin (ctorsOfT synK.outss s_K.val) := c_K.cast (bevK.dims_prim_ctors s_K)
      let jK := Fin.castAdd synK.registry.length s_K
      let fields_K := synK.fields jK c_K_out
      let wrFn := fun (i : Fin (ι.ctors s c').nfields) =>
        ((dec.ctorPerm (.inl s) c').toLean ⟨i.val, by
          dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val
      let g_val := wrFn f'
      ∃ (hgK : g_val < fields_K.length) (hkl : synK.universes.length = ι.nlevels)
        (hordLen : (ordIdsBefore bevK jK c_K_out g_val).length = f'.val),
        let gK : Fin fields_K.length := ⟨g_val, hgK⟩
        let args_K := synK.args jK c_K_out gK
        let tail_K := synK.tails jK c_K_out gK
        let t_K := OpenTermH.bindRaw false args_K tail_K
        let ordIds_K := ordIdsBefore bevK jK c_K_out g_val
        (∀ i : Fin f'.val, ∃ hi_lt : wrFn (i.castLE (Nat.le_of_lt f'.isLt)) < fields_K.length,
          ordIds_K[i.val]'(by dsimp [ordIds_K]; omega) = (fields_K[wrFn (i.castLE (Nat.le_of_lt f'.isLt))]'hi_lt).1) ∧
        (synK.P.map Prod.fst ++ ordIds_K).Nodup ∧
        t_K.ClosedAt 0 ∧ ScopedT (synK.P.map Prod.fst ++ ordIds_K) t_K ∧
        (∀ p ∈ args_K, OpenTerm.NoPriv p.2) ∧ OpenTerm.NoPriv tail_K ∧
        Reads P.E .all P.ρ synK.universes bevK.universes_nodup
          (LocalTele.ofCtx (hkl ▸ ((P.E.get η).block.params ++
            ((P.E.get η).block.ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt))))
          (localMapT (synK.P.map Prod.fst ++ ordIds_K) (ι.nparams + f'.val))
          (OpenTerm.close bev.priv t_K)
          (hkl ▸ (((P.E.get η).block.ctors s c').ordinary f').type) ∧
        (∃ u_f, P.E[hkl ▸ ((P.E.get η).block.params ++
          ((P.E.get η).block.ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt))] ⊢
          (hkl ▸ (((P.E.get η).block.ctors s c').ordinary f').type) : .sort u_f) := by
    intro ι hJ η hη dec hdec s c' f'
    subst hJ; subst hη
    have hdec1 := rolesK.indDecor_mono .here (blockDecor P₀ bK synK bevK) rfl
    rw [hdec] at hdec1; cases hdec1
    dsimp only
    let jK := Fin.castAdd synK.registry.length s
    let c_K_out := c'.cast (bevK.dims_prim_ctors s)
    let evK := bevK.ctor jK c_K_out
    let fields_K := synK.fields jK c_K_out
    have hlt_f : f'.val < evK.ordFields.length := f'.isLt
    let g_ev : Fin evK.nf := evK.ordFields[f'.val]'hlt_f
    have hwr_eq : ∀ (i : Fin evK.ordFields.length),
        (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
          dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
          have := i.isLt; dsimp only [evK, jK, c_K_out] at this; omega⟩).val =
        (evK.ordFields[i]).val := by
      intro i
      change ((evK.stablePerm).toLean ⟨i.val, _⟩).val = (evK.ordFields[i]).val
      simp only [CtorEv.stablePerm, dite_eq_left i.isLt, Fin.val_cast]; rfl
    have hg_eq : (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨f'.val, by
        dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
        have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val = g_ev.val :=
      hwr_eq f'
    have hgK : g_ev.val < fields_K.length := by rw [← bevK.dims_ctor]; exact g_ev.isLt
    have hordLen : (evK.ordBefore g_ev.val).length = f'.val := evK.ordBefore_ordFields_get f'
    have hord_ids_len : (ordIdsBefore bevK jK c_K_out g_ev.val).length = f'.val := by
      simp [ordIdsBefore, evK, hordLen]
    refine ⟨by rw [hg_eq]; exact hgK, rfl, by rw [hg_eq]; exact hord_ids_len, ?_⟩
    have hordTake : evK.ordBefore g_ev.val = evK.ordFields.take f'.val := by
      have hpw : evK.ordFields.Pairwise (fun x y : Fin evK.nf => x.val < y.val) := by
        unfold CtorEv.ordFields
        exact ((List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp [hij]) :
          (List.finRange evK.nf).Pairwise (fun x y : Fin evK.nf => x.val < y.val)).filter _
      have hsub : ∀ {xs : List (Fin evK.nf)} (hpw : xs.Pairwise (fun x y => x.val < y.val))
          (k : Nat) (hk : k < xs.length),
          xs.filter (fun x => decide (x.val < (xs[k]'hk).val)) = xs.take k := by
        intro xs; induction xs with
        | nil => intro _ k hk; simp at hk
        | cons x rest ih =>
          intro hpw k hk; cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.take_zero, List.filter_cons, Nat.lt_irrefl,
              decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [List.filter_eq_nil_iff]
            intro y hy; simp [Nat.not_lt.mpr (Nat.le_of_lt ((List.pairwise_cons.mp hpw).1 y hy))]
          | succ k' =>
            simp only [List.getElem_cons_succ, List.take_succ_cons, List.filter_cons]
            have hlt' := (List.pairwise_cons.mp hpw).1 _ (List.getElem_mem (by simp at hk; omega : k' < rest.length))
            simp only [hlt', decide_true, ↓reduceIte]
            exact congrArg (x :: ·) (ih (List.pairwise_cons.mp hpw).2 k' (by simp at hk; omega))
      have hordDef : evK.ordBefore g_ev.val = evK.ordFields.filter (fun x => decide (x.val < g_ev.val)) := by
        unfold CtorEv.ordBefore CtorEv.ordFields
        rw [List.filter_filter]
      rw [hordDef]; exact hsub hpw f'.val hlt_f
    let gK : Fin fields_K.length := ⟨g_ev.val, hgK⟩
    let args_K := synK.args jK c_K_out gK
    let tail_K := synK.tails jK c_K_out gK
    let t_K := OpenTermH.bindRaw false args_K tail_K
    have hopenK := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out
    have hnd_allK : (synK.P.map Prod.fst ++ fields_K.map Prod.fst).Nodup := hopenK.2.2.2.2.1
    have hnd_take : (synK.P.map Prod.fst ++ (fields_K.take g_ev.val).map Prod.fst).Nodup := by
      have hsub : List.Sublist (synK.P.map Prod.fst ++ (fields_K.take g_ev.val).map Prod.fst)
          (synK.P.map Prod.fst ++ fields_K.map Prod.fst) :=
        List.Sublist.append (List.Sublist.refl _) ((List.take_sublist _ _).map _)
      exact hnd_allK.sublist hsub
    have hnd_ord : (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out g_ev.val).Nodup := by
      have h := ordIdsBefore_nodup_cv (bev := bevK) (j := jK) (cExp := c_K_out) (m := g_ev.val)
        (extraIds := []) g_ev.isLt.le (by simpa using hnd_take)
      simpa using h
    have hExitK := bevK.reads.2.2.1 jK c_K_out gK
    have hnotRec : evK.isRec g_ev = false := evK.ordFields_get_isRec f'
    have hOrdValInfo : ∃ (O : Expr (famAxSigs P₀.ζ synK.universes.length (bK.types.length + synK.registry.length))
          synK.universes.length (bevK.fe.np + g_ev.val)) (hO : _),
        evK.exit ⟨gK.val, by rw [bevK.dims_ctor]; exact gK.isLt⟩ = .ordinary O hO ∧
        O = evK.ordVal f' := by
      have hgcEq : (⟨gK.val, by rw [bevK.dims_ctor]; exact gK.isLt⟩ : Fin evK.nf) = g_ev := Fin.ext rfl
      cases hEx : evK.exit ⟨gK.val, by rw [bevK.dims_ctor]; exact gK.isLt⟩ with
      | ordinary O hO =>
        have hOeq : O = evK.ordVal f' := by
          unfold CtorEv.ordVal
          have hgoAux : ∀ (g1 g2 : Fin evK.nf) (hg1 : evK.isRec g1 = false) (hg2 : evK.isRec g2 = false)
              (hVal : g1.val = g2.val),
              (congrArg (fun k => Expr (famAxSigs P₀.ζ synK.universes.length (bK.types.length + synK.registry.length))
                synK.universes.length (bevK.fe.np + k)) hVal) ▸ evK.ordValAux g1 hg1 = evK.ordValAux g2 hg2 := by
            intro g1 g2 hg1 hg2 hVal; cases Fin.ext hVal; rfl
          have h1 : evK.ordValAux ⟨gK.val, by rw [bevK.dims_ctor]; exact gK.isLt⟩ (by rw [hgcEq]; exact hnotRec) =
              evK.ordValAux g_ev (evK.ordFields_get_isRec f') :=
            hgoAux ⟨gK.val, by rw [bevK.dims_ctor]; exact gK.isLt⟩ g_ev (by rw [hgcEq]; exact hnotRec) (evK.ordFields_get_isRec f') rfl
          have h2 : evK.ordValAux ⟨gK.val, by rw [bevK.dims_ctor]; exact gK.isLt⟩ (by rw [hgcEq]; exact hnotRec) = O := by
            unfold CtorEv.ordValAux
            split
            · rename_i O' _ h'; rw [hEx] at h'; cases h'; rfl
            · rename_i h'; rw [hEx] at h'; cases h'
          exact h2.symm.trans h1
        exact ⟨O, hO, rfl, hOeq⟩
      | recursive _ _ _ _ _ _ =>
        have hnr : evK.isRec ⟨gK.val, by rw [bevK.dims_ctor]; exact gK.isLt⟩ = false := by
          rw [hgcEq]; exact hnotRec
        simp [CtorEv.isRec, hEx] at hnr
    obtain ⟨O_ev, hO_ty, hExitEv_gc, hO_eq⟩ := hOrdValInfo
    have hSynExitK : synK.exits jK c_K_out gK = .ordinary := by
      have hE := bevK.reads.2.2.1 jK c_K_out gK
      dsimp only at hE
      rw [hExitEv_gc] at hE
      cases hS : synK.exits jK c_K_out gK with
      | ordinary => rfl
      | recursive _ _ => rw [hS] at hE; exact hE.elim
    have hrO_K : Reads bevK.fe.expEnv .all
        (expAxRoles P₀ bevK.fe bevK.primNames_nodup bevK.priv bevK.priv_inj bevK.priv_fresh bevK.names_fresh)
        synK.universes bevK.universes_nodup
        (LocalTele.ofCtx (bevK.fe.paramsUp (bK.types.length + synK.registry.length) ++
          teleTake evK.Φ g_ev.val g_ev.isLt.le))
        (localMapT (synK.P.map Prod.fst ++ (fields_K.take g_ev.val).map Prod.fst) (bevK.fe.np + g_ev.val))
        (OpenTerm.close bevK.priv t_K) (evK.ordVal f') := by
      have hE := bevK.reads.2.2.1 jK c_K_out gK
      dsimp only at hE
      rw [hSynExitK, hExitEv_gc] at hE
      rw [← hO_eq]
      exact hE.1
    have hO_ty' : bevK.fe.expEnv[bevK.fe.paramsUp (bK.types.length + synK.registry.length) ++
        teleTake evK.Φ g_ev.val g_ev.isLt.le] ⊢ evK.ordVal f' : .sort (evK.u g_ev) := by
      rw [← hO_eq]; exact hO_ty.right
    have hwalkK := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out gK
    have hwalkOrd := hwalkK.2.1
    rw [hSynExitK] at hwalkOrd
    have hargs_clean := fieldWalkT_clean_cv hwalkK.1
    have havPrivK := syn_ctor_avoidsPriv P₀ bK synK bevK layoutK jK c_K_out
    have hdomK_cl : (fields_K[gK]).2.ClosedAt 0 := hopenK.2.2.2.2.2.2.1 _ (List.getElem_mem gK.isLt)
    obtain ⟨bs_clK, tail_clK, hcw_clK, hbs_clK_lvl, htail_clK_lvl⟩ :=
      fieldWalkT_to_canonWalk hwalkK.1 (openTermH_lvlMapEq_refl _)
    have ⟨hbs_clK0, htail_clK0⟩ := canonWalk_closedAt_cv pred_defRows_closedAt_cv hcw_clK hdomK_cl
    have ht_cl : t_K.ClosedAt 0 := openTerm_closedAt_bindRaw
      (fun p hp => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        have hk' : k < bs_clK.length := by have := hbs_clK_lvl.length_eq; dsimp [args_K] at hk; omega
        exact openTerm_lvlMapEq_closedAt_cv ((List.forall₂_iff_get.mp hbs_clK_lvl).2 k hk' hk).2
          (hbs_clK0 _ (List.getElem_mem hk')))
      (openTerm_lvlMapEq_closedAt_cv htail_clK_lvl htail_clK0)
    have ht_avPriv : t_K.AvoidsPriv bevK.priv := avoidsPriv_bindRaw
      (fun p hp => (havPrivK.2.2.2 gK).1 p hp)
      (havPrivK.2.2.2 gK).2.1
    have ht_avoid : OpenTerm.mentions (blockActiveHeads bK synK.registry) t_K = false :=
      openTerm_mentions_bindRaw_false (fun p hp => (hargs_clean p hp).1) hwalkOrd.1
    have ht_indep : ∀ x ∈ recIdsBeforeT fields_K (synK.exits jK c_K_out) g_ev.val, t_K.freeIn x = false :=
      fun x hx => openTerm_freeIn_bindRaw_false (fun p hp => (hargs_clean p hp).2 x hx) (hwalkOrd.2 x hx)
    have hcol := reads_collapse_ord layoutK bevK jK c_K_out g_ev.val g_ev.isLt.le
      (k := 0) (Δ := .nil) (extraIds := []) .nil rfl (by simpa using hnd_take)
      ht_cl ht_avPriv ht_avoid ht_indep (by simpa using hrO_K) (by simpa using hO_ty')
    have hnoPriv_tK : OpenTerm.NoPriv t_K :=
      noPriv_of_reads_P_cv (fun a' => coord_none_of_not_mem_rows P₀ (bevK.priv_fresh a').1) hcol
    obtain ⟨hargs_noPriv, htail_noPriv⟩ := noPriv_of_bindRaw_cv hnoPriv_tK
    have ht_sc : ScopedT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out g_ev.val) t_K :=
      reads_scopedT_cv (by simpa using hcol)
    have hcol_ty : P₀.E[ordCtx P₀ evK g_ev.val g_ev.isLt.le] ⊢
        collapseExpr P₀ evK g_ev.val g_ev.isLt.le (evK.ordVal f') : .sort (evK.u g_ev) :=
      collapse_defeq P₀ evK g_ev.val g_ev.isLt.le hO_ty'
    have hcol_lift : Reads P.E .all P.ρ synK.universes bevK.universes_nodup
        (LocalTele.ofCtx (((ordCtx P₀ evK g_ev.val g_ev.isLt.le).map (.step .refl)).map extK.sigs))
        (localMapT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out g_ev.val)
          (bevK.fe.np + (evK.ordBefore g_ev.val).length))
        (OpenTerm.close bev.priv t_K)
        (((collapseExpr P₀ evK g_ev.val g_ev.isLt.le (evK.ordVal f')).map (.step .refl)).map extK.sigs) := by
      have h1 := Reads.map rolesK (Reads.map (blockRoles_extends P₀ bK synK bevK) (by simpa using hcol))
      rw [localTeleMap_ofCtx_cv, localTeleMap_ofCtx_cv, openTerm_close_eq_of_noPriv (priv₁ := bevK.priv) (priv₂ := bev.priv) hnoPriv_tK] at h1
      exact h1
    have hty_lift : P.E[((ordCtx P₀ evK g_ev.val g_ev.isLt.le).map (.step .refl)).map extK.sigs] ⊢
        (((collapseExpr P₀ evK g_ev.val g_ev.isLt.le (evK.ordVal f')).map (.step .refl)).map extK.sigs) :
        .sort (evK.u g_ev) :=
      (hcol_ty.map (Env.Prefix.step .refl)).map extK
    have hblk : (P.E.get (Head.here.map extK.sigs)).block =
        ((blockOf P₀ bK synK bevK).map (.step .refl)).map extK.sigs := by
      rw [Env.get_map extK Head.here]; rfl
    have hordCtxEq : ordCtx P₀ evK g_ev.val g_ev.isLt.le =
        ((blockOf P₀ bK synK bevK).params ++
          ((blockOf P₀ bK synK bevK).ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt)).castEnd
          (congrArg (bevK.fe.np + ·) hordLen.symm) := by
      rw [ordCtx_eq_ordinaryTeleAux P₀ bK synK bevK s c' g_ev.val g_ev.isLt.le]
      have hgoT : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂) (h1 : k₁ ≤ evK.ordFields.length) (h2 : k₂ ≤ evK.ordFields.length),
          (blockOf P₀ bK synK bevK).params ++ ((blockOf P₀ bK synK bevK).ctors s c').ordinaryTeleAux k₁ h1 =
          ((blockOf P₀ bK synK bevK).params ++ ((blockOf P₀ bK synK bevK).ctors s c').ordinaryTeleAux k₂ h2).castEnd
            (congrArg (bevK.fe.np + ·) hk.symm) := by
        intro k₁ k₂ hk h1 h2; subst hk; rfl
      exact hgoT hordLen _ _
    have hordCtxMap : ((ordCtx P₀ evK g_ev.val g_ev.isLt.le).map (.step .refl)).map extK.sigs =
        ((P.E.get (Head.here.map extK.sigs)).block.params ++
          ((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt)).castEnd
          (congrArg (bevK.fe.np + ·) hordLen.symm) := by
      rw [hordCtxEq, hblk]
      have hcastMap : ∀ {ζ₁ ζ₂ : Sigs} {ℓ a b₁ b₂ : Nat} (pre : Sigs.Prefix ζ₁ ζ₂) (h : b₁ = b₂)
          (G : Ctx ζ₁ ℓ a b₁), Ctx.map pre (G.castEnd h) = (Ctx.map pre G).castEnd h := by
        intro _ _ _ _ _ _ _ h _; subst h; rfl
      rw [hcastMap, hcastMap, Ctx.map_append, Ctx.map_append]
      simp only [Inductive.map, Ctor.map, Ctor.ordinaryTeleAux_map]
    have hcast_final : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (Γ : Ctx P.ζ synK.universes.length 0 m₂)
        (Γ₁ : Ctx P.ζ synK.universes.length 0 m₁)
        (hΓeq : Γ₁ = Γ.castEnd hm.symm)
        (e₀ : Expr P.ζ synK.universes.length m₁)
        (xs : List Nat) (t : Term),
        Reads P.E .all P.ρ synK.universes bevK.universes_nodup (.ofCtx Γ₁) (localMapT xs m₁) t e₀ →
        (P.E[Γ₁] ⊢ e₀ : .sort (evK.u g_ev)) →
        Reads P.E .all P.ρ synK.universes bevK.universes_nodup (.ofCtx Γ) (localMapT xs m₂) t (e₀.rename (Fin.cast hm)) ∧
        (P.E[Γ] ⊢ e₀.rename (Fin.cast hm) : .sort (evK.u g_ev)) := by
      intro m₁ m₂ hm Γ Γ₁ hΓeq e₀ xs t hr hty; subst hm; subst hΓeq
      have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
      rw [hid, Expr.rename_id]
      exact ⟨hr, hty⟩
    obtain ⟨hr_fin, hty_fin⟩ :=
      hcast_final (congrArg (bevK.fe.np + ·) hordLen) _ _ hordCtxMap _ _ _ hcol_lift hty_lift
    have heq_ord : ((((collapseExpr P₀ evK g_ev.val g_ev.isLt.le (evK.ordVal f')).map (.step .refl)).map extK.sigs).rename
        (Fin.cast (congrArg (bevK.fe.np + ·) hordLen))) =
        (((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinary f').type := by
      rw [hblk]
      simp only [Inductive.map, Ctor.map, Field.map, blockOf, Expr.map_rename]
      rfl
    rw [heq_ord] at hr_fin hty_fin
    have hord_ids_get : ∀ i : Fin f'.val,
        ∃ hi_lt : (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
          dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
          have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val < fields_K.length,
          (ordIdsBefore bevK jK c_K_out g_ev.val)[i.val]'(by omega) =
            (fields_K[(((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
              dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
              have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val]'hi_lt).1 := by
      intro i
      have hi_f : i.val < evK.ordFields.length := Nat.lt_trans i.isLt f'.isLt
      have hwr_i := hwr_eq ⟨i.val, hi_f⟩
      have hi_lt : (evK.ordFields[i.val]'hi_f).val < fields_K.length := by
        rw [← bevK.dims_ctor]; exact (evK.ordFields[i.val]'hi_f).isLt
      refine ⟨by rw [hwr_i]; exact hi_lt, ?_⟩
      simp only [ordIdsBefore, List.getElem_map]
      have hget := congrArg (fun l => l[i.val]?) hordTake
      have hi1 : i.val < (evK.ordBefore g_ev.val).length := by omega
      have hi2 : i.val < (evK.ordFields.take f'.val).length := by simp [List.length_take]; omega
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, List.getElem_take,
        Option.some.injEq] at hget
      have hveq : ((evK.ordBefore g_ev.val)[i.val]'hi1).val =
          (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
            dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
            have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val := by
        rw [hwr_i]; exact congrArg Fin.val hget
      have hgetEq := congrArg (fun idx => (fields_K[idx]?).map Prod.fst) hveq
      have h1' : ((evK.ordBefore g_ev.val)[i.val]'hi1).val < fields_K.length := by
        rw [← bevK.dims_ctor]; exact ((evK.ordBefore g_ev.val)[i.val]'hi1).isLt
      have h2' : (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
            dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
            have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val < fields_K.length := by
        rw [hwr_i]; exact hi_lt
      rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hgetEq
      simpa only [Option.map_some, Option.some.injEq] using hgetEq
    have hwr_fin_eq : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ < fields_K.length) (h2 : m₂ < fields_K.length)
        (hl1 : (ordIdsBefore bevK jK c_K_out m₁).length = f'.val)
        (hl2 : (ordIdsBefore bevK jK c_K_out m₂).length = f'.val),
        (∀ i : Fin f'.val, ∃ hi_lt : (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
            dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
            have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val < fields_K.length,
          (ordIdsBefore bevK jK c_K_out m₂)[i.val]'(by omega) =
          (fields_K[(((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
            dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
            have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val]'hi_lt).1) →
        (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out m₂).Nodup →
        (OpenTermH.bindRaw false (synK.args jK c_K_out ⟨m₂, h2⟩) (synK.tails jK c_K_out ⟨m₂, h2⟩)).ClosedAt 0 →
        ScopedT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out m₂)
          (OpenTermH.bindRaw false (synK.args jK c_K_out ⟨m₂, h2⟩) (synK.tails jK c_K_out ⟨m₂, h2⟩)) →
        (∀ p ∈ synK.args jK c_K_out ⟨m₂, h2⟩, OpenTerm.NoPriv p.2) →
        OpenTerm.NoPriv (synK.tails jK c_K_out ⟨m₂, h2⟩) →
        Reads P.E .all P.ρ synK.universes bevK.universes_nodup
          (LocalTele.ofCtx ((P.E.get (Head.here.map extK.sigs)).block.params ++
            ((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt)))
          (localMapT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out m₂) (bevK.fe.np + f'.val))
          (OpenTerm.close bev.priv (OpenTermH.bindRaw false (synK.args jK c_K_out ⟨m₂, h2⟩) (synK.tails jK c_K_out ⟨m₂, h2⟩)))
          (((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinary f').type →
        (∃ u_f, P.E[(P.E.get (Head.here.map extK.sigs)).block.params ++
          ((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt)] ⊢
          (((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinary f').type : .sort u_f) →
        (∀ i : Fin f'.val, ∃ hi_lt : (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
            dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
            have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val < fields_K.length,
          (ordIdsBefore bevK jK c_K_out m₁)[i.val]'(by omega) =
          (fields_K[(((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨i.val, by
            dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, blockSig]
            have := f'.isLt; dsimp only [blockSig] at this; omega⟩).val]'hi_lt).1) ∧
        (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out m₁).Nodup ∧
        (OpenTermH.bindRaw false (synK.args jK c_K_out ⟨m₁, h1⟩) (synK.tails jK c_K_out ⟨m₁, h1⟩)).ClosedAt 0 ∧
        ScopedT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out m₁)
          (OpenTermH.bindRaw false (synK.args jK c_K_out ⟨m₁, h1⟩) (synK.tails jK c_K_out ⟨m₁, h1⟩)) ∧
        (∀ p ∈ synK.args jK c_K_out ⟨m₁, h1⟩, OpenTerm.NoPriv p.2) ∧
        OpenTerm.NoPriv (synK.tails jK c_K_out ⟨m₁, h1⟩) ∧
        Reads P.E .all P.ρ synK.universes bevK.universes_nodup
          (LocalTele.ofCtx ((P.E.get (Head.here.map extK.sigs)).block.params ++
            ((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt)))
          (localMapT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out m₁) (bevK.fe.np + f'.val))
          (OpenTerm.close bev.priv (OpenTermH.bindRaw false (synK.args jK c_K_out ⟨m₁, h1⟩) (synK.tails jK c_K_out ⟨m₁, h1⟩)))
          (((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinary f').type ∧
        (∃ u_f, P.E[(P.E.get (Head.here.map extK.sigs)).block.params ++
          ((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinaryTeleAux f'.val (Nat.le_of_lt f'.isLt)] ⊢
          (((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinary f').type : .sort u_f) := by
      intro m₁ m₂ hm _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8; subst hm
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact hwr_fin_eq hg_eq (by rw [hg_eq]; exact hgK) hgK (by rw [hg_eq]; exact hord_ids_len) hord_ids_len
      hord_ids_get hnd_ord ht_cl ht_sc hargs_noPriv htail_noPriv hr_fin ⟨evK.u g_ev, hty_fin⟩
  exact hgo sig_eq (bev.entry a).η head_eqK (bev.entryDecor a) (bev.entryDecor_eq a) (bev.entry a).sort c f

private theorem openTerm_levelsIn_close_congr_cv {ps : List Name} {priv₁ priv₂ : Nat → Name} :
    ∀ {t : OpenTerm}, Term.LevelsIn ps (OpenTerm.close priv₁ t) → Term.LevelsIn ps (OpenTerm.close priv₂ t)
  | .bound _, h | .free _, h | .sort _, h | .natLit _, h | .strLit _, h => h
  | .const (.name _) _, h | .const (.priv _) _, h => h
  | .app f a, ⟨h1, h2⟩ => ⟨openTerm_levelsIn_close_congr_cv (t := f) h1, openTerm_levelsIn_close_congr_cv (t := a) h2⟩
  | .lam A B, ⟨h1, h2⟩ => ⟨openTerm_levelsIn_close_congr_cv (t := A) h1, openTerm_levelsIn_close_congr_cv (t := B) h2⟩
  | .pi A B, ⟨h1, h2⟩ => ⟨openTerm_levelsIn_close_congr_cv (t := A) h1, openTerm_levelsIn_close_congr_cv (t := B) h2⟩
  | .letE A v B, ⟨h1, h2, h3⟩ =>
    ⟨openTerm_levelsIn_close_congr_cv (t := A) h1, openTerm_levelsIn_close_congr_cv (t := v) h2,
      openTerm_levelsIn_close_congr_cv (t := B) h3⟩
  | .proj (.name _) _ s, h | .proj (.priv _) _ s, h => openTerm_levelsIn_close_congr_cv (t := s) h

private theorem dexpr_copyLevels_closedAt_cv {ps : List Name} {ls : List RawUniv} :
    ∀ {d d' : DExpr SessionHead} {k : Nat},
      (dexprToOpen d).ClosedAt k →
      DExpr.copyLevels ps ls d = some d' →
      (dexprToOpen d').ClosedAt k
  | .bound _, _, _, h, hc => by simp only [DExpr.copyLevels, Option.some.injEq] at hc; subst hc; exact h
  | .natLit _, _, _, h, hc => by simp only [DExpr.copyLevels, Option.some.injEq] at hc; subst hc; exact h
  | .strLit _, _, _, h, hc => by simp only [DExpr.copyLevels, Option.some.injEq] at hc; subst hc; exact h
  | .sort _, _, _, _, hc => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc; obtain ⟨_, _, rfl⟩ := hc; trivial
  | .const _ _, _, _, _, hc => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc; obtain ⟨_, _, rfl⟩ := hc; trivial
  | .app _ _, _, _, ⟨h1, h2⟩, hc => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, hc1, _, hc2, rfl⟩ := hc
    exact ⟨dexpr_copyLevels_closedAt_cv h1 hc1, dexpr_copyLevels_closedAt_cv h2 hc2⟩
  | .lam _ _, _, _, ⟨h1, h2⟩, hc => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, hc1, _, hc2, rfl⟩ := hc
    exact ⟨dexpr_copyLevels_closedAt_cv h1 hc1, dexpr_copyLevels_closedAt_cv h2 hc2⟩
  | .pi _ _, _, _, ⟨h1, h2⟩, hc => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, hc1, _, hc2, rfl⟩ := hc
    exact ⟨dexpr_copyLevels_closedAt_cv h1 hc1, dexpr_copyLevels_closedAt_cv h2 hc2⟩
  | .letE _ _ _, _, _, ⟨h1, h2, h3⟩, hc => by
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, hc1, _, hc2, _, hc3, rfl⟩ := hc
    exact ⟨dexpr_copyLevels_closedAt_cv h1 hc1, dexpr_copyLevels_closedAt_cv h2 hc2,
      dexpr_copyLevels_closedAt_cv h3 hc3⟩
  | .proj _ _ s, _, _, h, hc => by
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
    obtain ⟨w, hc1, rfl⟩ := hc; exact dexpr_copyLevels_closedAt_cv (d := s) (d' := w) h hc1

private theorem dexpr_lift_closedAt_cv :
    ∀ {d : DExpr SessionHead} {amt cut k : Nat},
      (dexprToOpen d).ClosedAt k →
      (dexprToOpen (DExpr.lift amt cut d)).ClosedAt (k + amt)
  | .bound i, amt, cut, k, h => by
    unfold DExpr.lift
    by_cases hlt : i < cut
    · simp only [hlt, ↓reduceIte, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at h ⊢; omega
    · simp only [hlt, ↓reduceIte, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at h ⊢; omega
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .natLit _, _, _, _, _ | .strLit _, _, _, _, _ => trivial
  | .app f a, _, _, _, ⟨h1, h2⟩ => ⟨dexpr_lift_closedAt_cv (d := f) h1, dexpr_lift_closedAt_cv (d := a) h2⟩
  | .lam A B, amt, cut, k, ⟨h1, h2⟩ =>
    ⟨dexpr_lift_closedAt_cv (d := A) h1, by
      have h := dexpr_lift_closedAt_cv (d := B) (amt := amt) (cut := cut + 1) h2
      simpa [Nat.add_right_comm] using h⟩
  | .pi A B, amt, cut, k, ⟨h1, h2⟩ =>
    ⟨dexpr_lift_closedAt_cv (d := A) h1, by
      have h := dexpr_lift_closedAt_cv (d := B) (amt := amt) (cut := cut + 1) h2
      simpa [Nat.add_right_comm] using h⟩
  | .letE A v B, amt, cut, k, ⟨h1, h2, h3⟩ =>
    ⟨dexpr_lift_closedAt_cv (d := A) h1, dexpr_lift_closedAt_cv (d := v) h2, by
      have h := dexpr_lift_closedAt_cv (d := B) (amt := amt) (cut := cut + 1) h3
      simpa [Nat.add_right_comm] using h⟩
  | .proj _ _ s, _, _, _, h => dexpr_lift_closedAt_cv (d := s) h

private theorem dexpr_instTerms_closedAt_cv {ps : List (DExpr SessionHead)} {np : Nat}
    (hps : ∀ p ∈ ps, (dexprToOpen p).ClosedAt np) :
    ∀ {d : DExpr SessionHead} {depth : Nat},
      (dexprToOpen d).ClosedAt (depth + ps.length) →
      (dexprToOpen (DExpr.instTerms ps depth d)).ClosedAt (depth + np)
  | .bound i, depth, h => by
    simp only [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at h
    dsimp [DExpr.instTerms]
    split
    · simp only [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt]; omega
    · next h1 =>
      have hlt : ps.length - 1 - (i - depth) < ps.length := by omega
      have hmem : ps[ps.length - 1 - (i - depth)]'hlt ∈ ps := List.getElem_mem hlt
      have hlift := dexpr_lift_closedAt_cv (amt := depth) (cut := 0) (hps _ hmem)
      simpa [Nat.add_comm] using hlift
  | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .app f a, _, ⟨h1, h2⟩ => ⟨dexpr_instTerms_closedAt_cv hps (d := f) h1, dexpr_instTerms_closedAt_cv hps (d := a) h2⟩
  | .lam A B, depth, ⟨h1, h2⟩ =>
    ⟨dexpr_instTerms_closedAt_cv hps (d := A) h1, by
      have h := dexpr_instTerms_closedAt_cv hps (d := B) (depth := depth + 1) (by simpa [Nat.add_right_comm] using h2)
      simpa [Nat.add_right_comm] using h⟩
  | .pi A B, depth, ⟨h1, h2⟩ =>
    ⟨dexpr_instTerms_closedAt_cv hps (d := A) h1, by
      have h := dexpr_instTerms_closedAt_cv hps (d := B) (depth := depth + 1) (by simpa [Nat.add_right_comm] using h2)
      simpa [Nat.add_right_comm] using h⟩
  | .letE A v B, depth, ⟨h1, h2, h3⟩ =>
    ⟨dexpr_instTerms_closedAt_cv hps (d := A) h1, dexpr_instTerms_closedAt_cv hps (d := v) h2, by
      have h := dexpr_instTerms_closedAt_cv hps (d := B) (depth := depth + 1) (by simpa [Nat.add_right_comm] using h3)
      simpa [Nat.add_right_comm] using h⟩
  | .proj _ _ s, _, h => dexpr_instTerms_closedAt_cv hps (d := s) h

private theorem dexprOpenAt_closedAt_cv {P : List OpenBinderT} {d : DExpr SessionHead}
    (hcl : (dexprToOpen d).ClosedAt P.length) :
    (dexprOpenAt P d).ClosedAt 0 := by
  have hgo : ∀ (t : OpenTerm) (k : Nat), t.ClosedAt (k + P.length) →
      (t.mapVars (fun d' i =>
        if h : 0 + d' ≤ i ∧ i - (0 + d') < (P.map Prod.fst).length then
          .free ((P.map Prod.fst)[(P.map Prod.fst).length - 1 - (i - (0 + d'))]'(by omega))
        else .bound i) (fun _ x => .free x) k).ClosedAt k := by
    intro t; induction t with
    | bound i =>
      intro k h
      unfold OpenTermH.mapVars
      by_cases hc : 0 + k ≤ i ∧ i - (0 + k) < (P.map Prod.fst).length
      · rw [dite_eq_left hc]; trivial
      · rw [dite_eq_right hc]
        simp only [List.length_map] at hc
        simp only [OpenTermH.ClosedAt] at h ⊢; omega
    | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
    | app _ _ ih1 ih2 => intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 k h2⟩
    | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
      intro k ⟨h1, h2⟩; exact ⟨ih1 k h1, ih2 (k + 1) (by simpa [Nat.add_right_comm] using h2)⟩
    | letE _ _ _ ih1 ih2 ih3 =>
      intro k ⟨h1, h2, h3⟩
      exact ⟨ih1 k h1, ih2 k h2, ih3 (k + 1) (by simpa [Nat.add_right_comm] using h3)⟩
    | proj _ _ _ ih => intro k h; exact ih k h
  exact hgo (dexprToOpen d) 0 (by simpa using hcl)

set_option maxHeartbeats 800000 in
-- Large proof context for specialized container ordinary-field walk setup.
/-- §2.1 container ordinary walk setup: for an ordinary field `f` of container constructor `(a, c)`
at written position `g := wr bev a c f`, produces the specialized start term `s_0`, its canonical
walk `(bs_s0, tail_s0)` in `P.rows` aligned on binder IDs with `syn.args j c_aux g`, and its
`defAuxEnv` reading `(Δ_s0, e_tail_s0)` convertible to `ty_defAux` in `defAuxOrdCtx`. -/
private theorem aux_ord_walk_setup {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hprov : P.Provenance) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    let e := bev.entry a
    let j := Fin.natAdd b.types.length a
    let c_aux := c.cast (bev.dims_aux_ctors a)
    let g := wr bev a c f
    let b_0 := (syn.fields j c_aux)[g].2
    let Γ_def := defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)
    let ty_defAux :=
      ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
        (pubToDefAux P b syn bev).sigs
    let ordIds := syn.P.map Prod.fst ++ ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt)
    ∃ (s_0 : OpenTerm) (bs_s0 : List OpenBinderT) (tail_s0 : OpenTerm)
      (uK bK_g : List Name)
      (Δ_s0 : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) (bev.fe.np + f.val + bs_s0.length))
      (e_tail_s0 : Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + bs_s0.length))
      (u_tail : Level syn.universes.length),
      GadgetsOK P.rows uK bK_g ∧
      PartialRepl syn.P (syn.universes.map .param) syn.registry s_0 b_0 ∧
      CanonWalk P.rows uK bK_g s_0 bs_s0 tail_s0 ∧
      (∀ k (hk1 : k < bs_s0.length) (hk2 : k < (syn.args j c_aux g).length),
        (bs_s0[k]'hk1).1 = ((syn.args j c_aux g)[k]'hk2).1) ∧
      (ordIds ++ bs_s0.map Prod.fst).Nodup ∧
      Term.LevelsIn syn.universes (OpenTerm.close bev.priv s_0) ∧
      ((defAuxEnv P b syn bev)[Γ_def ++ Δ_s0] ⊢ ok) ∧
      ((defAuxEnv P b syn bev)[Γ_def ++ Δ_s0] ⊢ e_tail_s0 : .sort u_tail) ∧
      (∀ k : Fin bs_s0.length,
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ_def ++ Δ_s0.take k.val (Nat.le_of_lt k.isLt)))
          (localMapT (ordIds ++ (bs_s0.take k.val).map Prod.fst) (bev.fe.np + f.val + k.val))
          (OpenTerm.close bev.priv (bs_s0[k]).2) (Δ_s0.proj k)) ∧
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (.ofCtx (Γ_def ++ Δ_s0))
        (localMapT (ordIds ++ bs_s0.map Prod.fst) (bev.fe.np + f.val + bs_s0.length))
        (OpenTerm.close bev.priv tail_s0) e_tail_s0 ∧
      ((defAuxEnv P b syn bev)[Γ_def] ⊢ ty_defAux ≡ Ctx.pi e_tail_s0 Δ_s0 typ) := by
  dsimp only
  let e := bev.entry a
  let j := Fin.natAdd b.types.length a
  let c_aux := c.cast (bev.dims_aux_ctors a)
  let g := wr bev a c f
  let b_0 := (syn.fields j c_aux)[g].2
  let Γ_def := defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)
  let ty_defAux :=
    ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
      (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
      (pubToDefAux P b syn bev).sigs
  let ordIds := syn.P.map Prod.fst ++ ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt)
  obtain ⟨inst⟩ := hprov e.η (auxEntry_not_seed P b syn bev a)
  let key := (syn.registry[a]).key
  let N := inst.b.types.map (·.sig.name)
  let us := key.rawLevels.map ULevel.ofRaw
  let ps := key.abstractedParams.map (dexprOpenAt syn.P)
  let s_K : Fin inst.b.types.length := e.sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
  let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst e.sort)
  let c_K_out : Fin (ctorsOfT inst.syn.outss s_K.val) := c_K.cast (inst.bev.dims_prim_ctors s_K)
  let jK := Fin.castAdd inst.syn.registry.length s_K
  let fields_K := inst.syn.fields jK c_K_out
  let fields_b := syn.fields j c_aux
  let P_K := inst.syn.P.map Prod.fst
  let extra_K := (fields_K.take g.val).map Prod.fst
  let extra_b := (fields_b.take g.val).map Prod.fst
  obtain ⟨hgK, hkl, hordLen, hordGet, hnd_ordK, htK_cl, htK_sc, hargs_noPriv, htail_noPriv, hrK_P, ⟨u_f, htyK_P⟩⟩ :=
    installed_ord_reads_P_cv bev a inst c f
  let gK : Fin fields_K.length := ⟨g.val, hgK⟩
  let args_K := inst.syn.args jK c_K_out gK
  let tail_K := inst.syn.tails jK c_K_out gK
  let args_b := syn.args j c_aux g
  let ordIds_K := ordIdsBefore inst.bev jK c_K_out g.val
  -- Define `θ` and `fl` aligning `P_K` → `ps`, `extra_K` → `extra_b`, and `args_K` → `args_b` / fresh ≥ M
  let allBIds := syn.P.map Prod.fst ++ fields_b.map Prod.fst ++ args_b.map Prod.fst
  let M := allBIds.foldl max 0 + 1
  let θ (x : Nat) : Option OpenTerm :=
    match P_K.idxOf? x with
    | some q => ps[q]?
    | none => none
  let fl (x : Nat) : Nat :=
    match extra_K.idxOf? x with
    | some idx => extra_b[idx]?.getD 0
    | none =>
      match (args_K.map Prod.fst).idxOf? x with
      | some idx => (args_b.map Prod.fst)[idx]?.getD (M + x)
      | none => M + x
  have hopenK := inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out
  have hwalkK := inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out gK
  have hnd_K_all : (P_K ++ fields_K.map Prod.fst).Nodup := hopenK.2.2.2.2.1
  have hnd_K_args : (P_K ++ extra_K ++ args_K.map Prod.fst).Nodup := hwalkK.2.2.1
  have hnd_PK : P_K.Nodup := (List.nodup_append.mp hnd_K_all).1
  have hnd_extraK : extra_K.Nodup :=
    ((List.nodup_append.mp hnd_K_all).2.1).sublist ((List.take_sublist _ _).map _)
  have hnd_argsK : (args_K.map Prod.fst).Nodup := (List.nodup_append.mp hnd_K_args).2.1
  have hPK_len : P_K.length = e.J.nparams := by
    have h1 : P_K.length = inst.b.params := by
      simpa [P_K, List.length_map] using inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : e.J.nparams = inst.b.params := by
      have h3 := congrArg IndSig.nparams inst.sig_eq; rw [← h3]; exact inst.bev.np_eq
    omega
  have hps_len : ps.length = e.J.nparams := by
    simpa [ps, key, List.length_map] using (bev.reads.2.2.2.2.2.1 a).2.2.1
  have hθ_P : ∀ q (hq1 : q < P_K.length) (hq2 : q < ps.length), θ (P_K[q]'hq1) = some (ps[q]'hq2) := by
    intro q hq1 hq2
    have hidx := list_idxOf?_eq_of_nodup_getElem_cv hnd_PK hq1
    simp only [θ, hidx, List.getElem?_eq_getElem hq2]
  have hθ_none_ex : ∀ x ∈ extra_K, θ x = none := by
    intro x hx
    have hnot : x ∉ P_K := by
      intro hmem
      exact (List.nodup_append.mp hnd_K_all).2.2 x hmem x ((List.take_sublist _ _).map _ |>.subset hx) rfl
    simp only [θ, List.idxOf?_eq_none_iff.mpr hnot]
  have hθ_none_args : ∀ x ∈ args_K.map Prod.fst, θ x = none := by
    intro x hx
    have hnot : x ∉ P_K := by
      intro hmem
      exact (List.nodup_append.mp hnd_K_args).2.2 x (List.mem_append_left _ hmem) x hx rfl
    simp only [θ, List.idxOf?_eq_none_iff.mpr hnot]
  have hlen_exK : extra_K.length = g.val := by
    simp only [extra_K, List.length_map, List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt hgK)
  have hlen_exB : extra_b.length = g.val := by
    simp only [extra_b, List.length_map, List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt g.isLt)
  have hfl_ex : ∀ q (hq1 : q < extra_K.length) (hq2 : q < extra_b.length), fl (extra_K[q]'hq1) = extra_b[q]'hq2 := by
    intro q hq1 hq2
    have hidx := list_idxOf?_eq_of_nodup_getElem_cv hnd_extraK hq1
    simp only [fl, hidx, List.getElem?_eq_getElem hq2, Option.getD_some]
  have hfl_ord : ∀ q : Fin f.val,
      fl (ordIds_K[q.val]'(by have : ordIds_K.length = f.val := hordLen; omega)) =
        (ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt))[q.val]'(by
          rw [ordIdsOfEntry_length]; exact q.isLt) := by
    intro q
    obtain ⟨hq_lt, hq_eq⟩ := hordGet q
    have hmono := inst.perm_ord_mono (bev.entryDecor_eq a) e.sort c (q.castLE (Nat.le_of_lt f.isLt)) f q.isLt
    have hwr_lt : (wr bev a c (q.castLE (Nat.le_of_lt f.isLt))).val < g.val := hmono
    have hlt_exK : (wr bev a c (q.castLE (Nat.le_of_lt f.isLt))).val < extra_K.length := by omega
    have hlt_exB : (wr bev a c (q.castLE (Nat.le_of_lt f.isLt))).val < extra_b.length := by omega
    have hget_exK : extra_K[(wr bev a c (q.castLE (Nat.le_of_lt f.isLt))).val]'hlt_exK =
        (fields_K[(wr bev a c (q.castLE (Nat.le_of_lt f.isLt))).val]'hq_lt).1 := by
      simp [extra_K]
    change fl ((ordIdsBefore inst.bev jK c_K_out g.val)[q.val]'(by
      have hlen : (ordIdsBefore inst.bev jK c_K_out g.val).length = f.val := hordLen
      omega)) = _
    rw [hq_eq]
    have hfl_q := hfl_ex _ hlt_exK hlt_exB
    rw [hget_exK] at hfl_q
    rw [hfl_q]
    simp only [extra_b, ordIdsOfEntry, List.getElem_map, List.getElem_take, List.getElem_finRange]
    rfl
  have hfl_args : ∀ (k : Nat) (hk : k < args_K.length),
      fl (args_K[k]'hk).1 =
        if hkb : k < args_b.length then (args_b[k]'hkb).1 else M + (args_K[k]'hk).1 := by
    intro k hk
    have hnotEx : (args_K[k]'hk).1 ∉ extra_K := by
      intro hmem
      exact (List.nodup_append.mp hnd_K_args).2.2 _ (List.mem_append_right _ hmem) _
        (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩) rfl
    have hidxA : (args_K.map Prod.fst).idxOf? (args_K[k]'hk).1 = some k := by
      have h1 := list_idxOf?_eq_of_nodup_getElem_cv hnd_argsK (by simp; exact hk : k < (args_K.map Prod.fst).length)
      simpa using h1
    simp only [fl, List.idxOf?_eq_none_iff.mpr hnotEx, hidxA]
    by_cases hkb : k < args_b.length
    · have hkb' : k < (args_b.map Prod.fst).length := by simp; exact hkb
      simp only [hkb, ↓reduceDIte, List.getElem?_eq_getElem hkb', Option.getD_some, List.getElem_map]
    · have hkb' : (args_b.map Prod.fst).length ≤ k := by simp; exact Nat.le_of_not_lt hkb
      simp only [hkb, ↓reduceDIte, List.getElem?_eq_none hkb', Option.getD_none]
  -- Apply `specOrigin_init`
  have hspecInit := specOrigin_init hlay bev a inst c g θ fl hθ_P hθ_none_ex hfl_ex
  dsimp only at hspecInit
  obtain ⟨hgK', specDom_g, ⟨hspecLen, hspecDom⟩, hPR0, hSpec0⟩ := hspecInit
  let s_0 := openAtDepth 0 (syn.P.map Prod.fst ++ extra_b) (dexprToOpen specDom_g)
  -- `s_0` has `LevelsIn syn.universes`
  have hs0_lvl : Term.LevelsIn syn.universes (OpenTerm.close bev.priv s_0) := by
    obtain ⟨hspecLen2, hbodyLvl⟩ := specCtorBody_levelsIn_cv hlay bev a inst c
    have hdomLvl := dexpr_piDomainAt_levelsIn_cv hspecDom hbodyLvl
    exact openAtDepth_levelsIn_cv (syn.P.map Prod.fst ++ extra_b) 0 hdomLvl
  -- Lift `inst.layout`'s `FieldWalkAtT` to `CanonWalk` on `inst.P₀.rows`
  obtain ⟨bs_K, tail_K_c, hcwK, hbsK_lvl, htailK_lvl⟩ :=
    fieldWalkT_to_canonWalk hwalkK.1 (openTermH_lvlMapEq_refl _)
  -- Transport `hcwK` across `hSpec0` using `canonWalk_specOrigin_fwd`!
  have hregClosed_b := (reg_closed_and_former_cv hlay bev).1
  have hps_cl : ∀ p ∈ ps, p.ClosedAt 0 := by
    intro p hp; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp; exact (hregClosed_b a d hd).1
  have hθ_cl : ∀ x p, θ x = some p → p.ClosedAt 0 := by
    intro x p hEq
    simp only [θ] at hEq
    cases hidx : P_K.idxOf? x with
    | none => rw [hidx] at hEq; cases hEq
    | some q =>
      rw [hidx] at hEq
      exact hps_cl p (List.mem_of_getElem? hEq)
  have hhitPs_cl : ∀ a₁ p, p ∈ (specOrigin_hitData a inst a₁).choose_spec.choose.map (dexprOpenAt syn.P) →
      p.ClosedAt 0 := by
    intro a₁ p hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    have hmapM := (specOrigin_hitData a inst a₁).choose_spec.choose_spec.2
    have hcl_K : ∀ q ∈ (inst.syn.registry[a₁]).key.abstractedParams, (dexprToOpen q).ClosedAt P_K.length := by
      intro q hq
      obtain ⟨_, _, hargsLen, hargsRd⟩ := inst.bev.reads.2.2.2.2.2.1 a₁
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      have hi' : i < (inst.bev.entry a₁).J.nparams := by simp only [List.length_map] at hargsLen; omega
      have hcl_t := reads_closedAt (hargsRd ⟨i, hi'⟩).1
      have hcl_o := openTerm_closedAt_of_close_cv inst.bev.priv (by simpa [List.getElem_map] using hcl_t)
      have hnpK : inst.bev.fe.np = P_K.length := by
        have h1 : P_K.length = inst.b.params := by
          simpa [P_K, List.length_map] using inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := inst.bev.np_eq; omega
      rwa [← hnpK]
    have habs_cl : ∀ q ∈ key.abstractedParams, (dexprToOpen q).ClosedAt syn.P.length := by
      intro q hq
      obtain ⟨_, _, hargsLen, hargsRd⟩ := bev.reads.2.2.2.2.2.1 a
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      have hi' : i < e.J.nparams := by
        have hlenAbs : key.abstractedParams.length = e.J.nparams := by
          simpa [key, List.length_map] using hargsLen
        omega
      have hcl_t := reads_closedAt (hargsRd ⟨i, hi'⟩).1
      have hcl_o := openTerm_closedAt_of_close_cv bev.priv (by simpa [List.getElem_map] using hcl_t)
      have hnpB : bev.fe.np = syn.P.length := by
        have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := bev.np_eq; omega
      rwa [← hnpB]
    have hgo : ∀ {qs ds : List (DExpr SessionHead)},
        (∀ q ∈ qs, (dexprToOpen q).ClosedAt P_K.length) →
        qs.mapM (fun q => (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
          (DExpr.instTerms key.abstractedParams 0)) = some ds →
        ∀ d' ∈ ds, (dexprToOpen d').ClosedAt syn.P.length := by
      intro qs; induction qs with
      | nil => intro ds _ hm d' hd'; simp [Pure.pure] at hm; subst hm; cases hd'
      | cons q rest ih =>
        intro ds hqs hm d' hd'
        simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.map_eq_some_iff,
          Option.some.injEq] at hm
        obtain ⟨d0, ⟨qc, hqc, rfl⟩, ds', hds', rfl⟩ := hm
        rcases List.mem_cons.mp hd' with rfl | hmem
        · have hcl1 := dexpr_copyLevels_closedAt_cv (hqs q (List.mem_cons_self ..)) hqc
          have hlen_abs : key.abstractedParams.length = P_K.length := by
            have : key.abstractedParams.length = ps.length := by simp [ps]
            omega
          simpa [Nat.zero_add] using dexpr_instTerms_closedAt_cv habs_cl (depth := 0) (by simpa [hlen_abs] using hcl1)
        · exact ih (fun x hx => hqs x (List.mem_cons_of_mem _ hx)) hds' d' hmem
    exact dexprOpenAt_closedAt_cv (hgo hcl_K hmapM d hd)
  have hgK_P0 : GadgetsOK inst.P₀.rows inst.syn.unaryGadgets inst.syn.binaryGadgets :=
    inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgK_P : GadgetsOK P.rows inst.syn.unaryGadgets inst.syn.binaryGadgets :=
    gadgetsOK_mono_cv (fun r hr => inst.rows_sub r (List.mem_append_left _ hr)) hgK_P0
  have huN : ∀ n ∈ inst.syn.unaryGadgets, n ∉ N := by
    intro n hn hmem
    obtain ⟨r, hr, hnm, _⟩ := hgK_P0.1 n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨s', hs', rfl⟩ := List.mem_iff_getElem.mp ht
    exact inst.bev.names_fresh _ (primNamesFn_mem_blockRowNames inst.b inst.syn ⟨s', hs'⟩)
      (List.mem_map.mpr ⟨r, hr, hnm⟩)
  have hbN : ∀ n ∈ inst.syn.binaryGadgets, n ∉ N := by
    intro n hn hmem
    obtain ⟨r, hr, hnm, _⟩ := hgK_P0.2 n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨s', hs', rfl⟩ := List.mem_iff_getElem.mp ht
    exact inst.bev.names_fresh _ (primNamesFn_mem_blockRowNames inst.b inst.syn ⟨s', hs'⟩)
      (List.mem_map.mpr ⟨r, hr, hnm⟩)
  have hfst_bsK : bs_K.map Prod.fst = args_K.map Prod.fst := by
    apply List.ext_getElem
    · simp only [List.length_map]; exact hbsK_lvl.length_eq
    · intro k hk1 hk2
      simp only [List.length_map] at hk1 hk2
      simp only [List.getElem_map]
      exact ((List.forall₂_iff_get.mp hbsK_lvl).2 k hk1 hk2).1
  have hnone_bsK : ∀ p ∈ bs_K, θ p.1 = none := by
    intro p hp
    apply hθ_none_args
    rw [← hfst_bsK]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨bs_s0, tail_s0, hcw_s0_P0, hbs_s0_rel, htail_s0_spec, htail_s0_lvl⟩ :=
    canonWalk_specOrigin_fwd hθ_cl hps_cl hhitPs_cl (pred_defRows_specOrigin_cv inst.bev)
      huN hbN hSpec0 hcwK hnone_bsK hs0_lvl
  have hcw_s0 : CanonWalk P.rows inst.syn.unaryGadgets inst.syn.binaryGadgets s_0 bs_s0 tail_s0 :=
    canonWalk_mono_rows (fun r hr => inst.rows_sub r (List.mem_append_left _ hr)) hcw_s0_P0
  -- Align `bs_s0` binder IDs with `args_b` and prove `(ordIds ++ bs_s0.map Prod.fst).Nodup`
  have hlen_bs : bs_s0.length = args_K.length :=
    hbs_s0_rel.length_eq.symm.trans hbsK_lvl.length_eq
  have hids_bs : ∀ k (hk1 : k < bs_s0.length) (hk2 : k < args_b.length),
      (bs_s0[k]'hk1).1 = (args_b[k]'hk2).1 := by
    intro k hk1 hk2
    have hkK : k < bs_K.length := by have := hbs_s0_rel.length_eq; omega
    have hkA : k < args_K.length := by omega
    have h1 : (bs_s0[k]'hk1).1 = fl (bs_K[k]'hkK).1 := by
      simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbs_s0_rel).2 k hkK hk1).1
    have h2 : (bs_K[k]'hkK).1 = (args_K[k]'hkA).1 := by
      simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbsK_lvl).2 k hkK hkA).1
    rw [h1, h2, hfl_args k hkA]
    simp [hk2]
  have hnd_ord_bs : (ordIds ++ bs_s0.map Prod.fst).Nodup := by
    have hwalkB := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c_aux g
    have hnd_ord_only : ordIds.Nodup := ordIdsOfEntry_sublist_take hlay bev hprov a c f.val (Nat.le_of_lt f.isLt)
    have hnd_argsB : (args_b.map Prod.fst).Nodup := (List.nodup_append.mp hwalkB.2.2.1).2.1
    have hord_lt_M : ∀ x ∈ ordIds, x < M := by
      intro x hx
      apply lt_list_max_succ_cv allBIds
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))
    have hargsB_lt_M : ∀ x ∈ args_b.map Prod.fst, x < M :=
      fun x hx => lt_list_max_succ_cv allBIds x (List.mem_append_right _ hx)
    have hord_disj_argsB : ∀ x ∈ ordIds, ∀ y ∈ args_b.map Prod.fst, x ≠ y := by
      intro x hx y hy hEq; subst hEq
      have hdisj := (List.nodup_append.mp hwalkB.2.2.1).2.2
      rcases List.mem_append.mp hx with h1 | h2
      · exact hdisj x (List.mem_append_left _ h1) x hy rfl
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
        have hmono := inst.perm_ord_mono (bev.entryDecor_eq a) e.sort c (i.castLE (Nat.le_of_lt f.isLt)) f i.isLt
        have hlt_g : (wr bev a c (i.castLE (Nat.le_of_lt f.isLt))).val < g.val := hmono
        have hmem_ex : (fields_b[wr bev a c (i.castLE (Nat.le_of_lt f.isLt))]).1 ∈ extra_b := by
          have hlt' : (wr bev a c (i.castLE (Nat.le_of_lt f.isLt))).val < (fields_b.take g.val).length := by
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt g.isLt)]; exact hlt_g
          exact List.mem_map.mpr ⟨_, List.getElem_mem hlt', by simp⟩
        exact hdisj _ (List.mem_append_right _ hmem_ex) _ hy rfl
    rw [List.nodup_append]
    refine ⟨hnd_ord_only, ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro i₁ i₂ hEq
      have hi1 : i₁.val < bs_s0.length := by have := i₁.isLt; simp at this; exact this
      have hi2 : i₂.val < bs_s0.length := by have := i₂.isLt; simp at this; exact this
      have hi1K : i₁.val < bs_K.length := by have := hbs_s0_rel.length_eq; omega
      have hi2K : i₂.val < bs_K.length := by have := hbs_s0_rel.length_eq; omega
      have hi1A : i₁.val < args_K.length := by omega
      have hi2A : i₂.val < args_K.length := by omega
      simp only [List.getElem_map] at hEq
      have ha1 : (bs_s0[i₁.val]'hi1).1 = fl (args_K[i₁.val]'hi1A).1 := by
        have p1 : (bs_s0[i₁.val]'hi1).1 = fl (bs_K[i₁.val]'hi1K).1 := by
          simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbs_s0_rel).2 i₁.val hi1K hi1).1
        have p2 : (bs_K[i₁.val]'hi1K).1 = (args_K[i₁.val]'hi1A).1 := by
          simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbsK_lvl).2 i₁.val hi1K hi1A).1
        rw [p1, p2]
      have ha2 : (bs_s0[i₂.val]'hi2).1 = fl (args_K[i₂.val]'hi2A).1 := by
        have p1 : (bs_s0[i₂.val]'hi2).1 = fl (bs_K[i₂.val]'hi2K).1 := by
          simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbs_s0_rel).2 i₂.val hi2K hi2).1
        have p2 : (bs_K[i₂.val]'hi2K).1 = (args_K[i₂.val]'hi2A).1 := by
          simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbsK_lvl).2 i₂.val hi2K hi2A).1
        rw [p1, p2]
      rw [ha1, hfl_args i₁.val hi1A, ha2, hfl_args i₂.val hi2A] at hEq
      by_cases hb1 : i₁.val < args_b.length <;> by_cases hb2 : i₂.val < args_b.length
      · simp only [hb1, hb2, ↓reduceDIte] at hEq
        have hinj := List.nodup_iff_injective_getElem.mp hnd_argsB
        have hFin := hinj (a₁ := ⟨i₁.val, by simp; exact hb1⟩) (a₂ := ⟨i₂.val, by simp; exact hb2⟩) (by simpa using hEq)
        have hVal : (⟨i₁.val, by simp; exact hb1⟩ : Fin (args_b.map Prod.fst).length).val =
            (⟨i₂.val, by simp; exact hb2⟩ : Fin (args_b.map Prod.fst).length).val := congrArg Fin.val hFin
        exact Fin.ext hVal
      · simp only [hb1, hb2, ↓reduceDIte] at hEq
        have := hargsB_lt_M (args_b[i₁.val]'hb1).1 (List.mem_map.mpr ⟨_, List.getElem_mem hb1, rfl⟩)
        omega
      · simp only [hb1, hb2, ↓reduceDIte] at hEq
        have := hargsB_lt_M (args_b[i₂.val]'hb2).1 (List.mem_map.mpr ⟨_, List.getElem_mem hb2, rfl⟩)
        omega
      · simp only [hb1, hb2, ↓reduceDIte] at hEq
        have hargEq : (args_K[i₁.val]'hi1A).1 = (args_K[i₂.val]'hi2A).1 := by omega
        have hinj := List.nodup_iff_injective_getElem.mp hnd_argsK
        have hFin := hinj (a₁ := ⟨i₁.val, by simp; exact hi1A⟩) (a₂ := ⟨i₂.val, by simp; exact hi2A⟩) (by simpa using hargEq)
        have hVal : (⟨i₁.val, by simp; exact hi1A⟩ : Fin (args_K.map Prod.fst).length).val =
            (⟨i₂.val, by simp; exact hi2A⟩ : Fin (args_K.map Prod.fst).length).val := congrArg Fin.val hFin
        exact Fin.ext hVal
    · intro x hx y hy hEq; subst hEq
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hkS : k < bs_s0.length := by simp at hk; exact hk
      have hkK : k < bs_K.length := by have := hbs_s0_rel.length_eq; omega
      have hkA : k < args_K.length := by omega
      simp only [List.getElem_map] at hx
      have hak : (bs_s0[k]'hkS).1 = fl (args_K[k]'hkA).1 := by
        have p1 : (bs_s0[k]'hkS).1 = fl (bs_K[k]'hkK).1 := by
          simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbs_s0_rel).2 k hkK hkS).1
        have p2 : (bs_K[k]'hkK).1 = (args_K[k]'hkA).1 := by
          simpa [List.get_eq_getElem] using ((List.forall₂_iff_get.mp hbsK_lvl).2 k hkK hkA).1
        rw [p1, p2]
      rw [hak, hfl_args k hkA] at hx
      by_cases hkb : k < args_b.length
      · simp only [hkb, ↓reduceDIte] at hx
        exact hord_disj_argsB _ hx _ (List.mem_map.mpr ⟨_, List.getElem_mem hkb, rfl⟩) rfl
      · simp only [hkb, ↓reduceDIte] at hx
        have := hord_lt_M _ hx; omega
  -- Bridge `t_K` (`args_K, tail_K`) to `t_K_canon` (`bs_K, tail_K_c`) in `P.E` via `reads_lvlMapEq_exists`
  let t_K_canon := OpenTermH.bindRaw false bs_K tail_K_c
  have hbsK_lvl_rev : List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) args_K bs_K := by
    have hgo : ∀ {xs ys : List OpenBinderT},
        List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) xs ys →
        List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) ys xs := by
      intro xs ys h; induction h with
      | nil => exact .nil
      | cons h1 _ ih => exact .cons ⟨h1.1.symm, openTermH_lvlMapEq_symm h1.2⟩ ih
    exact hgo hbsK_lvl
  have htK_lvlEq : OpenTermH.LvlMapEq (OpenTermH.bindRaw false args_K tail_K) t_K_canon :=
    openTerm_lvlMapEq_bindRaw_cv hbsK_lvl_rev (openTermH_lvlMapEq_symm htailK_lvl)
  have hfK_lvl : Term.LevelsIn inst.syn.universes (OpenTerm.close bev.priv (fields_K[gK]).2) :=
    openTerm_levelsIn_close_congr_cv (reads_levelsIn_cv (inst.bev.reads.2.1 jK c_K_out gK).1.1)
  have ⟨hbsK_in, htailKc_in⟩ := canonWalk_levelsIn_cv
    (fun r hr v hints hk hu hp => (pred_defRows_specOrigin_cv inst.bev r hr v hints hk hu hp).2.2.1) hcwK hfK_lvl
  have htKc_in : Term.LevelsIn inst.syn.universes (OpenTerm.close bev.priv t_K_canon) :=
    openTerm_levelsIn_bindRaw_cv hbsK_in htailKc_in
  have hrK_canon : Reads P.E .all P.ρ inst.syn.universes inst.bev.universes_nodup
      (LocalTele.ofCtx (hkl ▸ ((P.E.get e.η).block.params ++
        ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt))))
      (localMapT (P_K ++ ordIds_K) (e.J.nparams + f.val))
      (OpenTerm.close bev.priv t_K_canon)
      (hkl ▸ (((P.E.get e.η).block.ctors e.sort c).ordinary f).type) :=
    reads_lvlMapEq_exists inst.bev.universes_nodup htK_lvlEq htKc_in hrK_P
  -- Transport `hrK_canon` to `defAuxEnv[Γ_def]` via `specOpen_reads_open`!
  have hus_den : List.Forall₂ (ULevel.Denotes syn.universes) us
      (List.ofFn fun idx => e.us (idx.cast hkl)) := by
    obtain ⟨husLen, husDen⟩ := (bev.reads.2.2.2.2.2.1 a).2.1
    rw [List.forall₂_iff_get]
    refine ⟨by simp only [List.length_ofFn]; exact husLen.trans hkl.symm, fun idx h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hidx : idx < e.J.nlevels := by
      have : us.length = e.J.nlevels := husLen
      omega
    exact husDen ⟨idx, hidx⟩
  have hθ_spec : ∀ q : Fin e.J.nparams,
      θ (P_K[q.val]'(by omega)) = some (dexprOpenAt syn.P (key.abstractedParams[q.val]'(by
        have h := (bev.reads.2.2.2.2.2.1 a).2.2.1
        have hlenAbs : key.abstractedParams.length = e.J.nparams := by simpa [key, List.length_map] using h
        omega))) := by
    intro q
    have hq := hθ_P q.val (by omega) (by omega)
    simp only [ps, List.getElem_map] at hq
    exact hq
  have hθ_none_ordK : ∀ x ∈ ordIds_K, θ x = none := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi_f : i < f.val := by
      have : ordIds_K.length = f.val := hordLen
      omega
    obtain ⟨hi_lt, hi_eq⟩ := hordGet ⟨i, hi_f⟩
    have hmono := inst.perm_ord_mono (bev.entryDecor_eq a) e.sort c
      ((⟨i, hi_f⟩ : Fin f.val).castLE (Nat.le_of_lt f.isLt)) f hi_f
    have hmem_ex : (fields_K[(wr bev a c ((⟨i, hi_f⟩ : Fin f.val).castLE (Nat.le_of_lt f.isLt))).val]'hi_lt).1 ∈ extra_K := by
      have hlt' : (wr bev a c ((⟨i, hi_f⟩ : Fin f.val).castLE (Nat.le_of_lt f.isLt))).val < (fields_K.take g.val).length := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hgK)]; exact hmono
      exact List.mem_map.mpr ⟨_, List.getElem_mem hlt', by simp⟩
    change θ ((ordIdsBefore inst.bev jK c_K_out g.val)[i]'hi) = none
    rw [hi_eq]; exact hθ_none_ex _ hmem_ex
  have htKc_cl : t_K_canon.ClosedAt 0 := openTerm_lvlMapEq_closedAt_cv htK_lvlEq htK_cl
  have htKc_sc : ScopedT (P_K ++ ordIds_K) t_K_canon := reads_scopedT_cv hrK_canon
  have hr_spec := specOpen_reads_open (bev := bev) hlay a inst.bev.universes_nodup hkl hus_den
    (ordinaryTeleAux_teleWF_cv e.η P.wf e.sort c f.val (Nat.le_of_lt f.isLt))
    htKc_cl hPK_len hordLen (ordIdsOfEntry_length bev a c f.val (Nat.le_of_lt f.isLt))
    htKc_sc hnd_ordK (ordIdsOfEntry_sublist_take hlay bev hprov a c f.val (Nat.le_of_lt f.isLt))
    θ fl hθ_spec hθ_none_ordK hfl_ord hrK_canon htyK_P
  -- Simplify `specOpen_reads_open` output to `Γ_def` and `ty_defAux`
  dsimp only at hr_spec
  have hΞ_eq : localTeleMap (pubToDefAux P b syn bev).sigs
      (LocalTele.ofCtx (bev.fe.paramsUp b.types.length ++
        Ctx.substN e.d f.val (((((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux f.val (Nat.le_of_lt f.isLt)).map
          (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}))) =
      LocalTele.ofCtx Γ_def := by
    rw [localTeleMap_ofCtx_cv]; rfl
  have hty_eq : (((((hkl ▸ (((P.E.get e.η).block.ctors e.sort c).ordinary f).type).map
      (famAxPrefix P.ζ syn.universes.length b.types.length)){hkl ▸ e.us}).subst (Subst.liftN e.d f.val)).map
      (pubToDefAux P b syn bev).sigs) = ty_defAux := by
    have hgo : ∀ {ℓ₁ ℓ₂ : Nat} (h : ℓ₁ = ℓ₂) (x : Expr P.ζ ℓ₂ (e.J.nparams + f.val))
        (us' : Param ℓ₂ → Level syn.universes.length),
        ((h ▸ x).map (famAxPrefix P.ζ syn.universes.length b.types.length)){h ▸ us'} =
          (x.map (famAxPrefix P.ζ syn.universes.length b.types.length)){us'} := by
      intro ℓ₁ ℓ₂ h x us'; subst h; rfl
    dsimp only [ty_defAux]
    rw [hgo hkl]
  rw [hΞ_eq, hty_eq] at hr_spec
  -- Rewrite `specOpen ... t_K_canon` via `specOpen_bindRaw_cv`
  let bs_spec := bs_K.map fun p => (fl p.1, specOpen inst.syn.universes us θ fl p.2)
  let tail_spec := specOpen inst.syn.universes us θ fl tail_K_c
  have hsp_bind : specOpen inst.syn.universes us θ fl t_K_canon = OpenTermH.bindRaw false bs_spec tail_spec := by
    have hfl_bsK_eq : bs_K.map (fun p => fl p.1) = bs_s0.map Prod.fst := by
      apply List.ext_getElem
      · simp only [List.length_map]; exact hbs_s0_rel.length_eq
      · intro k hk1 hk2
        simp only [List.length_map] at hk1 hk2
        simp only [List.getElem_map]
        exact ((List.forall₂_iff_get.mp hbs_s0_rel).2 k hk1 hk2).1.symm
    have hfl_ordK_eq : ordIds_K.map fl = ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt) := by
      apply List.ext_getElem
      · simp only [List.length_map, ordIdsOfEntry_length]; exact hordLen
      · intro k hk1 hk2
        simp only [List.length_map] at hk1
        simp only [List.getElem_map]
        have hkf : k < f.val := by have : ordIds_K.length = f.val := hordLen; omega
        exact hfl_ord ⟨k, hkf⟩
    have hnd_ord_bs' : (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt) ++
        bs_s0.map Prod.fst).Nodup := hnd_ord_bs
    have hsc_drop : ∀ {xs : List Nat} {bs : List OpenBinderT} {z : OpenTerm},
        ScopedT xs (OpenTermH.bindRaw false bs z) →
        ∀ k ≤ bs.length, ScopedT (xs ++ (bs.take k).map Prod.fst) (OpenTermH.bindRaw false (bs.drop k) z) := by
      intro xs bs z hsc k
      induction k generalizing xs bs with
      | zero => intro _; simpa using hsc
      | succ k' ih =>
        intro hk
        cases bs with
        | nil => simp at hk
        | cons b0 rest =>
          rcases b0 with ⟨i0, A0⟩
          have hB_abs : ScopedT xs ((OpenTermH.bindRaw false rest z).abstractAt i0 0) := hsc.2
          have hB_sc : ScopedT (xs ++ [i0]) (OpenTermH.bindRaw false rest z) := by
            have hgo : ∀ (t : OpenTerm) (d : Nat), ScopedT xs (t.abstractAt i0 d) → ScopedT (xs ++ [i0]) t := by
              intro t; induction t with
              | bound _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
              | free y =>
                intro d hy
                by_cases hEq : y = i0
                · subst hEq; exact List.mem_append_right _ (List.mem_singleton_self _)
                · unfold OpenTermH.abstractAt OpenTermH.mapVars at hy
                  simp only [hEq, ↓reduceIte, ScopedT] at hy
                  exact List.mem_append_left _ hy
              | app _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 d h1, ih2 d h2⟩
              | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => intro d ⟨h1, h2⟩; exact ⟨ih1 d h1, ih2 (d + 1) h2⟩
              | letE _ _ _ ih1 ih2 ih3 => intro d ⟨h1, h2, h3⟩; exact ⟨ih1 d h1, ih2 d h2, ih3 (d + 1) h3⟩
              | proj _ _ _ ih => intro d h1; exact ih d h1
            exact hgo _ 0 hB_abs
          have hrec := ih hB_sc (by simp at hk; omega)
          simpa [List.append_assoc] using hrec
    apply specOpen_bindRaw_cv (xs := P_K ++ ordIds_K)
    · exact hnone_bsK
    · intro p hp x q hxq
      have hq_mem : q ∈ ps := by
        simp only [θ] at hxq
        cases h0 : P_K.idxOf? x with
        | none => rw [h0] at hxq; cases hxq
        | some idx => rw [h0] at hxq; exact List.mem_of_getElem? hxq
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq_mem
      have hq_sc : ScopedT (syn.P.map Prod.fst) (dexprOpenAt syn.P d) := (hregClosed_b a d hd).2
      have hfl_mem : fl p.1 ∈ bs_s0.map Prod.fst := by
        rw [← hfl_bsK_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      by_cases hfr : (dexprOpenAt syn.P d).freeIn (fl p.1) = true
      · exfalso
        have hinP := freeIn_of_scopedT_cv hq_sc (fl p.1) hfr
        exact (List.nodup_append.mp hnd_ord_bs').2.2 _ (List.mem_append_left _ hinP) _ hfl_mem rfl
      · exact Bool.eq_false_iff.mpr hfr
    · intro p hp x hx hneq hθx
      have hx_notPK : x ∉ P_K := by
        intro hmem
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hmem
        have h1 := hθ_P q hq (by omega); rw [hθx] at h1; cases h1
      have hp_mem : fl p.1 ∈ bs_s0.map Prod.fst := by
        rw [← hfl_bsK_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hx with hx1 | hx2
      · rcases List.mem_append.mp hx1 with hxP | hxOrd
        · exact absurd hxP hx_notPK
        · have hfx_mem : fl x ∈ ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt) := by
            rw [← hfl_ordK_eq]; exact List.mem_map.mpr ⟨x, hxOrd, rfl⟩
          exact (List.nodup_append.mp hnd_ord_bs').2.2 (fl x) (List.mem_append_right _ hfx_mem) (fl p.1) hp_mem
      · obtain ⟨k1, hk1, hkx⟩ := List.mem_iff_getElem.mp hx2
        obtain ⟨k2, hk2, rfl⟩ := List.mem_iff_getElem.mp hp
        have hk1' : k1 < bs_K.length := by simp at hk1; exact hk1
        simp only [List.getElem_map] at hkx
        have hneIdx : k1 ≠ k2 := fun hEq => hneq (by subst hEq; exact hkx.symm)
        have hnd_bsS0 : (bs_K.map fun q => fl q.1).Nodup := by
          rw [hfl_bsK_eq]; exact (List.nodup_append.mp hnd_ord_bs').2.1
        have hinj := List.nodup_iff_injective_getElem.mp hnd_bsS0
        intro hflEq
        have hfin := hinj (a₁ := ⟨k1, by simp; exact hk1'⟩) (a₂ := ⟨k2, by simp; exact hk2⟩)
          (by simpa [hkx] using hflEq)
        exact hneIdx (congrArg Fin.val hfin)
    · exact hsc_drop htKc_sc
  rw [hsp_bind] at hr_spec
  -- Extract typing of `ty_defAux` from `defAuxOrdCtx_wf` at `f.val + 1`!
  have hty_defAux : ∃ u_def, (defAuxEnv P b syn bev)[Γ_def] ⊢ ty_defAux : .sort u_def := by
    have hwf_next := defAuxOrdCtx_wf (bev := bev) a c (f.val + 1) f.isLt
    rw [defAuxOrdCtx_snoc bev a c f] at hwf_next
    cases hwf_next with
    | snoc _ hty => exact hty
  obtain ⟨u_def, hty_def⟩ := hty_defAux
  have hΓ_def_wf : (defAuxEnv P b syn bev)[Γ_def] ⊢ ok :=
    defAuxOrdCtx_wf (bev := bev) a c f.val (Nat.le_of_lt f.isLt)
  have hordIds_len : ordIds.length = bev.fe.np + f.val := by
    have hnp : syn.P.length = bev.fe.np := by
      have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 := bev.np_eq; omega
    simp only [ordIds, List.length_append, List.length_map, ordIdsOfEntry_length, hnp]
  have hnd_ord_bsSpec : (ordIds ++ bs_spec.map Prod.fst).Nodup := by
    have hfstEq : bs_spec.map Prod.fst = bs_s0.map Prod.fst := by
      apply List.ext_getElem
      · simp only [bs_spec, List.length_map]; exact hbs_s0_rel.length_eq
      · intro k hk1 hk2
        simp only [bs_spec, List.length_map] at hk1 hk2
        simp only [bs_spec, List.getElem_map]
        exact ((List.forall₂_iff_get.mp hbs_s0_rel).2 k hk1 hk2).1.symm
    rwa [hfstEq]
  have hdomK_cl : (fields_K[gK]).2.ClosedAt 0 := hopenK.2.2.2.2.2.2.1 _ (List.getElem_mem gK.isLt)
  have ⟨hbsK_cl, htailKc_cl⟩ := canonWalk_closedAt_cv pred_defRows_closedAt_cv hcwK hdomK_cl
  have hspec_bs_cl : ∀ k : Fin bs_spec.length, (bs_spec[k]).2.ClosedAt 0 := by
    intro k
    have hkK : k.val < bs_K.length := by have := k.isLt; simp only [bs_spec, List.length_map] at this; exact this
    simpa [bs_spec] using specOpen_closedAt hθ_cl (hbsK_cl _ (List.getElem_mem hkK))
  have hspec_tail_cl : tail_spec.ClosedAt 0 := specOpen_closedAt hθ_cl htailKc_cl
  obtain ⟨Δ_spec, e_tail_spec, u_tail, hpi_eq, hΓ_spec, htail_ty, hspec_doms, hspec_tail⟩ :=
    reads_bindRaw_inv hordIds_len hnd_ord_bsSpec hΓ_def_wf
      (fun p hp => by obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp; exact hspec_bs_cl ⟨k, hk⟩)
      hspec_tail_cl hr_spec hty_def
  -- Build `mids` function from `hbs_s0_rel` and apply `specTele_to_canonTele_cv`
  have hlen_bsK_s0 : bs_K.length = bs_s0.length := hbs_s0_rel.length_eq
  let mids : Fin bs_s0.length → OpenTerm := fun k =>
    (((List.forall₂_iff_get.mp hbs_s0_rel).2 k.val (by omega) k.isLt).2).choose
  have hnoPriv_bsK : ∀ k : Fin bs_K.length, OpenTerm.NoPriv (bs_K[k]).2 := by
    intro k
    have hkA : k.val < args_K.length := by have := hbsK_lvl.length_eq; omega
    have hlvl := ((List.forall₂_iff_get.mp hbsK_lvl).2 k.val k.isLt hkA).2
    exact noPriv_of_lvlMapEq_cv (openTermH_lvlMapEq_symm hlvl) (hargs_noPriv _ (List.getElem_mem hkA))
  have hnoPriv_tailK : OpenTerm.NoPriv tail_K_c :=
    noPriv_of_lvlMapEq_cv (openTermH_lvlMapEq_symm htailK_lvl) htail_noPriv
  have hlen_spec : bs_spec.length = bs_s0.length := by simp [bs_spec, hlen_bsK_s0]
  have hids_spec : ∀ k : Fin bs_s0.length, (bs_spec[k.val]'(by omega)).1 = (bs_s0[k]).1 := by
    intro k
    simp only [bs_spec, List.getElem_map]
    exact ((List.forall₂_iff_get.mp hbs_s0_rel).2 k.val (by omega) k.isLt).1.symm
  have husLen_K : us.length = inst.syn.universes.length := by
    have h1 := (bev.reads.2.2.2.2.2.1 a).2.1.1
    simp only [us, key, List.length_map] at h1 ⊢
    omega
  have hlvlM : ∀ k : Fin bs_s0.length,
      OpenTermH.LvlMapEq (bs_spec[k.val]'(by omega)).2 (mids k) ∧
      Term.LevelsIn syn.universes (OpenTerm.close bev.priv (mids k)) ∧
      UnannotatesT inst.syn.unaryGadgets inst.syn.binaryGadgets (mids k) (bs_s0[k]).2 := by
    intro k
    obtain ⟨hsp, hun, hlv⟩ := (((List.forall₂_iff_get.mp hbs_s0_rel).2 k.val (by omega) k.isLt).2).choose_spec
    have hnp := hnoPriv_bsK ⟨k.val, by omega⟩
    have hlvl_eq := specOrigin_noPriv_lvlMapEq_specOpen inst.bev.universes_nodup husLen_K
      (hPK_len.trans hps_len.symm) (fun q => hθ_P q.val q.isLt (by omega)) hsp hnp
    refine ⟨?_, hlv, hun⟩
    simpa only [bs_spec, List.getElem_map, List.get_eq_getElem, us, key, mids] using hlvl_eq
  have htail_lvl : OpenTermH.LvlMapEq tail_spec tail_s0 :=
    specOrigin_noPriv_lvlMapEq_specOpen inst.bev.universes_nodup husLen_K
      (hPK_len.trans hps_len.symm) (fun q => hθ_P q.val q.isLt (by omega)) htail_s0_spec hnoPriv_tailK
  obtain ⟨Δ_s0, e_tail_s0, hΓ_s0, hty_s0, hdoms_s0, hr_tail_s0, hpi_conv⟩ :=
    specTele_to_canonTele_cv hlay hgK_P hΓ_def_wf mids hlen_spec hids_spec hspec_bs_cl hlvlM
      htail_lvl htail_s0_lvl hΓ_spec hspec_doms hspec_tail htail_ty
  refine ⟨s_0, bs_s0, tail_s0, inst.syn.unaryGadgets, inst.syn.binaryGadgets, Δ_s0, e_tail_s0, u_tail,
    hgK_P, hPR0, hcw_s0, hids_bs, hnd_ord_bs, hs0_lvl, hΓ_s0, hty_s0, hdoms_s0, hr_tail_s0, ?_⟩
  change (defAuxEnv P b syn bev)[Γ_def] ⊢ ty_defAux ≡ Ctx.pi e_tail_s0 Δ_s0 typ
  rw [hpi_eq]
  exact hpi_conv

/-! ### §2.2 Joint induction (`ordCtx_ren_wf_and_nonChild`, `ordCtx_ren_wf`, `aux_ordNonChild_defAux`, `aux_ordNonChild`) -/

private theorem ctx_pi_append_cv {ζ : Sigs} {ℓ a b c : Nat}
    (Δ₁ : Ctx ζ ℓ a b) (Δ₂ : Ctx ζ ℓ b c) (ret : Expr ζ ℓ c) :
    Ctx.pi ret (Δ₁ ++ Δ₂) = Ctx.pi (Ctx.pi ret Δ₂) Δ₁ := by
  induction Δ₂ with
  | nil => rfl
  | snoc _ _ ih => exact ih _

private theorem tele_castEnd_trans_cv {α : Nat → Type} {a b c d : Nat}
    (h1 : b = c) (h2 : c = d) (t : Tele α a b) :
    (t.castEnd h1).castEnd h2 = t.castEnd (h1.trans h2) := by
  subst h1; subst h2; rfl

private theorem ctx_split_cv {ζ : Sigs} {ℓ n k₁ : Nat} :
    ∀ {k₂ : Nat} (Δ : Ctx ζ ℓ n (n + k₁ + k₂)),
      ∃ (Δ₁ : Ctx ζ ℓ n (n + k₁)) (Δ₂ : Ctx ζ ℓ (n + k₁) (n + k₁ + k₂)),
        Δ = Δ₁ ++ Δ₂ := by
  intro k₂; induction k₂ with
  | zero => intro Δ; exact ⟨Δ, .nil, rfl⟩
  | succ k₂' ih =>
    intro Δ
    cases Δ with
    | snoc Δ' A =>
      obtain ⟨Δ₁, Δ₂', h⟩ := ih Δ'
      exact ⟨Δ₁, Δ₂'.snoc A, by subst h; rfl⟩

private theorem tele_nil_eq_cv {α : Nat → Type} {a : Nat} (Δ : Tele α a a) : Δ = .nil := by
  cases Δ with
  | nil => rfl
  | snoc Δ' _ => exact absurd Δ'.le (Nat.not_le_of_gt (Nat.lt_succ_self _))

private theorem tele_snoc_exists_cv {α : Nat → Type} {a b : Nat} (Δ : Tele α a (b + 1)) (hle : a ≤ b) :
    ∃ (Δ' : Tele α a b) (A : α b), Δ = Δ'.snoc A := by
  cases Δ with
  | nil => omega
  | snoc Δ' A => exact ⟨Δ', A, rfl⟩

private theorem tele_snoc_castEnd_cv {ζ : Sigs} {ℓ n m₁ m₂ : Nat} (h : m₁ = m₂)
    (Δ : Ctx ζ ℓ n m₁) (B : Expr ζ ℓ m₁) :
    (Δ.snoc B).castEnd (congrArg (· + 1) h) = (Δ.castEnd h).snoc (B.rename (Fin.cast h)) := by
  subst h
  have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
  simp only [Tele.castEnd, hid, Expr.rename_id]

private theorem ctx_take_append_left_cv {ζ : Sigs} {ℓ n k₁ : Nat} :
    ∀ {k₂ : Nat} (Δ₁ : Ctx ζ ℓ n (n + k₁)) (Δ₂ : Ctx ζ ℓ (n + k₁) (n + k₁ + k₂))
      (k : Nat) (hk₁ : k ≤ k₁) (hk : k ≤ k₁ + k₂),
      Ctx.take (d := k₁ + k₂) ((Δ₁ ++ Δ₂).castEnd (Nat.add_assoc n k₁ k₂) : Ctx ζ ℓ n (n + (k₁ + k₂))) k hk =
        Δ₁.take k hk₁ := by
  intro k₂; induction k₂ with
  | zero =>
    intro Δ₁ Δ₂ k hk₁ hk
    have hnil := tele_nil_eq_cv Δ₂
    subst hnil; rfl
  | succ k₂' ih =>
    intro Δ₁ Δ₂ k hk₁ hk
    obtain ⟨Δ₂', A, rfl⟩ := tele_snoc_exists_cv Δ₂ (Nat.le_add_right _ _)
    have hcast := tele_snoc_castEnd_cv (Nat.add_assoc n k₁ k₂') (Δ₁ ++ Δ₂') A
    change Ctx.take (d := (k₁ + k₂') + 1)
      (((Δ₁ ++ Δ₂').snoc A).castEnd (congrArg (· + 1) (Nat.add_assoc n k₁ k₂'))) k hk = _
    rw [hcast, ctx_take_snoc_le_cv _ _ k (by omega)]
    exact ih Δ₁ Δ₂' k hk₁ (by omega)

private theorem ctx_take_append_right_cv {ζ : Sigs} {ℓ n k₁ : Nat} :
    ∀ {k₂ : Nat} (Δ₁ : Ctx ζ ℓ n (n + k₁)) (Δ₂ : Ctx ζ ℓ (n + k₁) (n + k₁ + k₂))
      (j : Nat) (hj : j ≤ k₂),
      (Ctx.take (d := k₁ + k₂) ((Δ₁ ++ Δ₂).castEnd (Nat.add_assoc n k₁ k₂) : Ctx ζ ℓ n (n + (k₁ + k₂)))
        (k₁ + j) (by omega)).castEnd (Nat.add_assoc n k₁ j).symm =
        Δ₁ ++ Δ₂.take j hj := by
  intro k₂; induction k₂ with
  | zero =>
    intro Δ₁ Δ₂ j hj
    have hnil := tele_nil_eq_cv Δ₂
    subst hnil
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [Ctx.take_zero] using Ctx.take_full Δ₁
  | succ k₂' ih =>
    intro Δ₁ Δ₂ j hj
    obtain ⟨Δ₂', A, rfl⟩ := tele_snoc_exists_cv Δ₂ (Nat.le_add_right _ _)
    have hcast := tele_snoc_castEnd_cv (Nat.add_assoc n k₁ k₂') (Δ₁ ++ Δ₂') A
    by_cases hje : j = k₂' + 1
    · subst hje
      rw [Ctx.take_full, Ctx.take_full, tele_castEnd_trans_cv]
      rfl
    · change (Ctx.take (d := (k₁ + k₂') + 1)
        (((Δ₁ ++ Δ₂').snoc A).castEnd (congrArg (· + 1) (Nat.add_assoc n k₁ k₂')))
        (k₁ + j) (by omega)).castEnd (Nat.add_assoc n k₁ j).symm = _
      rw [hcast, ctx_take_snoc_le_cv _ _ (k₁ + j) (by omega), ctx_take_snoc_le_cv _ _ j (by omega)]
      exact ih Δ₁ Δ₂' j (by omega)

private theorem ctx_proj_append_left_cv {ζ : Sigs} {ℓ n k₁ : Nat} :
    ∀ {k₂ : Nat} (Δ₁ : Ctx ζ ℓ n (n + k₁)) (Δ₂ : Ctx ζ ℓ (n + k₁) (n + k₁ + k₂))
      (j : Fin k₁),
      Ctx.proj ⟨j.val, by omega⟩ ((Δ₁ ++ Δ₂).castEnd (Nat.add_assoc n k₁ k₂) : Ctx ζ ℓ n (n + (k₁ + k₂))) =
        Δ₁.proj j := by
  intro k₂; induction k₂ with
  | zero =>
    intro Δ₁ Δ₂ j
    have hnil := tele_nil_eq_cv Δ₂
    subst hnil; rfl
  | succ k₂' ih =>
    intro Δ₁ Δ₂ j
    obtain ⟨Δ₂', A, rfl⟩ := tele_snoc_exists_cv Δ₂ (Nat.le_add_right _ _)
    have hcast := tele_snoc_castEnd_cv (Nat.add_assoc n k₁ k₂') (Δ₁ ++ Δ₂') A
    change Ctx.proj (k := (k₁ + k₂') + 1) (Fin.castSucc ⟨j.val, by omega⟩)
      (((Δ₁ ++ Δ₂').snoc A).castEnd (congrArg (· + 1) (Nat.add_assoc n k₁ k₂'))) = _
    rw [hcast, Ctx.proj_castSucc]
    exact ih Δ₁ Δ₂' j

private theorem partialRepl_closedAt_bwd_cv {P : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    (hregCl : ∀ a : Fin reg.length, ∀ p ∈ reg[a].key.abstractedParams, (dexprOpenAt P p).ClosedAt 0)
    {s b : OpenTerm} {d : Nat} (h : PartialRepl P lsB reg s b) (hc : b.ClosedAt d) :
    s.ClosedAt d := by
  have hcl_mono : ∀ {x : OpenTerm} {d₁ d₂ : Nat}, d₁ ≤ d₂ → x.ClosedAt d₁ → x.ClosedAt d₂ := by
    intro x; induction x with
    | bound i => intro d₁ d₂ hle hi; exact Nat.lt_of_lt_of_le hi hle
    | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ _ _; trivial
    | app _ _ ih1 ih2 => intro d₁ d₂ hle ⟨h1, h2⟩; exact ⟨ih1 hle h1, ih2 hle h2⟩
    | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => intro d₁ d₂ hle ⟨h1, h2⟩; exact ⟨ih1 hle h1, ih2 (Nat.succ_le_succ hle) h2⟩
    | letE _ _ _ ih1 ih2 ih3 =>
      intro d₁ d₂ hle ⟨h1, h2, h3⟩; exact ⟨ih1 hle h1, ih2 hle h2, ih3 (Nat.succ_le_succ hle) h3⟩
    | proj _ _ _ ih => intro d₁ d₂ hle h1; exact ih hle h1
  suffices hmain : ∀ (k : Nat) (s b : OpenTerm) (d : Nat),
      sizeOf s ≤ k → PartialRepl P lsB reg s b → b.ClosedAt d → s.ClosedAt d from
    hmain (sizeOf s) s b d le_rfl h hc
  intro k; induction k with
  | zero => intro s _ _ hsz; cases s <;> simp at hsz
  | succ k ih =>
    intro s b d hsz hpr hcb
    cases hpr with
    | bound => exact hcb
    | free | sort | const | natLit | strLit => trivial
    | app h1 h2 =>
      exact ⟨ih _ _ _ (by simp at hsz; omega) h1 hcb.1, ih _ _ _ (by simp at hsz; omega) h2 hcb.2⟩
    | lam h1 h2 =>
      exact ⟨ih _ _ _ (by simp at hsz; omega) h1 hcb.1, ih _ _ _ (by simp at hsz; omega) h2 hcb.2⟩
    | pi h1 h2 =>
      exact ⟨ih _ _ _ (by simp at hsz; omega) h1 hcb.1, ih _ _ _ (by simp at hsz; omega) h2 hcb.2⟩
    | letE h1 h2 h3 =>
      exact ⟨ih _ _ _ (by simp at hsz; omega) h1 hcb.1, ih _ _ _ (by simp at hsz; omega) h2 hcb.2.1,
        ih _ _ _ (by simp at hsz; omega) h3 hcb.2.2⟩
    | @proj _ _ s₀ s₀' h1 => exact ih s₀ s₀' d (by simp at hsz; omega) h1 hcb
    | @hit a rest_s rest_b hrest =>
      rw [closedAt_apps_iff_cv] at hcb ⊢
      refine ⟨trivial, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hyP | hyR
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hyP
        exact hcl_mono (Nat.zero_le d) (hregCl a p hp)
      · have hgo : ∀ {rs rb : List OpenTerm},
            List.Forall₂ (PartialRepl P lsB reg) rs rb →
            (∀ x ∈ rs, sizeOf x ≤ k) →
            (∀ z ∈ rb, z.ClosedAt d) → ∀ z ∈ rs, z.ClosedAt d := by
          intro rs rb hfa
          induction hfa with
          | nil => intro _ _ _ hz; cases hz
          | cons h1 _ ihf =>
            intro hsz_rs hrb z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ih _ _ d (hsz_rs _ (List.mem_cons_self ..)) h1 (hrb _ (List.mem_cons_self ..))
            · exact ihf (fun w hw => hsz_rs w (List.mem_cons_of_mem _ hw))
                (fun w hw => hrb w (List.mem_cons_of_mem _ hw)) z hz'
        exact hgo hrest
          (fun x hx => by
            have hlt := sizeOf_apps_gt_mem_cv
              (OpenTermH.const (.name reg[a].key.containerOcc) (reg[a].key.rawLevels.map ULevel.ofRaw))
              (reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s) x (List.mem_append_right _ hx)
            omega)
          (fun z hz => hcb.2 z (List.mem_append_right _ hz)) y hyR

private theorem noPriv_mentions_privList_cv {reg : Registry} : ∀ {t : OpenTerm},
    OpenTerm.NoPriv t →
    OpenTerm.mentions (List.ofFn fun a : Fin reg.length => SessionHead.priv a.val) t = false
  | .bound _, _ | .free _, _ | .sort _, _ | .natLit _, _ | .strLit _, _ => by simp [OpenTerm.mentions]
  | .const (.name _) _, _ => by
    unfold OpenTerm.mentions
    rw [Bool.eq_false_iff]
    intro h
    rw [List.contains_iff_exists_mem_beq] at h
    rcases h with ⟨x, hx, hbeq⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    cases hbeq
  | .const (.priv _) _, h => False.elim h
  | .app _ _, ⟨h1, h2⟩ => by simp [OpenTerm.mentions, noPriv_mentions_privList_cv h1, noPriv_mentions_privList_cv h2]
  | .lam _ _, ⟨h1, h2⟩ | .pi _ _, ⟨h1, h2⟩ => by
    simp [OpenTerm.mentions, noPriv_mentions_privList_cv h1, noPriv_mentions_privList_cv h2]
  | .letE _ _ _, ⟨h1, h2, h3⟩ => by
    simp [OpenTerm.mentions, noPriv_mentions_privList_cv h1, noPriv_mentions_privList_cv h2, noPriv_mentions_privList_cv h3]
  | .proj (.name _) _ _, h => by
    unfold OpenTerm.mentions
    rw [Bool.or_eq_false_iff]
    refine ⟨?_, noPriv_mentions_privList_cv h⟩
    rw [Bool.eq_false_iff]
    intro h
    rw [List.contains_iff_exists_mem_beq] at h
    rcases h with ⟨x, hx, hbeq⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    cases hbeq
  | .proj (.priv _) _ _, h => False.elim h

private theorem ctx_proj_append_right_cv {ζ : Sigs} {ℓ n k₁ : Nat} :
    ∀ {k₂ : Nat} (Δ₁ : Ctx ζ ℓ n (n + k₁)) (Δ₂ : Ctx ζ ℓ (n + k₁) (n + k₁ + k₂))
      (j : Fin k₂),
      (Ctx.proj ⟨k₁ + j.val, by omega⟩
        ((Δ₁ ++ Δ₂).castEnd (Nat.add_assoc n k₁ k₂) : Ctx ζ ℓ n (n + (k₁ + k₂)))).rename
        (Fin.cast (Nat.add_assoc n k₁ j.val).symm) =
        Δ₂.proj j := by
  intro k₂; induction k₂ with
  | zero => intro _ _ j; exact Fin.elim0 j
  | succ k₂' ih =>
    intro Δ₁ Δ₂ j
    obtain ⟨Δ₂', A, rfl⟩ := tele_snoc_exists_cv Δ₂ (Nat.le_add_right _ _)
    have hcast := tele_snoc_castEnd_cv (Nat.add_assoc n k₁ k₂') (Δ₁ ++ Δ₂') A
    by_cases hje : j.val = k₂'
    · have h2 : j = Fin.last k₂' := Fin.ext hje
      subst h2
      change (Ctx.proj (k := (k₁ + k₂') + 1) (Fin.last (k₁ + k₂'))
        (((Δ₁ ++ Δ₂').snoc A).castEnd (congrArg (· + 1) (Nat.add_assoc n k₁ k₂')))).rename
        (Fin.cast (Nat.add_assoc n k₁ (Fin.last k₂').val).symm) = Ctx.proj (Fin.last k₂') (Δ₂'.snoc A)
      rw [hcast, Ctx.proj_last, Ctx.proj_last, Expr.rename_rename]
      have hid : Ren.comp (Fin.cast (Nat.add_assoc n k₁ (Fin.last k₂').val).symm)
          (Fin.cast (Nat.add_assoc n k₁ k₂')) = Ren.id := funext fun x => Fin.ext rfl
      rw [hid, Expr.rename_id]
    · have h2 : Ctx.proj j (Δ₂'.snoc A) = Ctx.proj ⟨j.val, by omega⟩ Δ₂' := by
        cases j with
        | mk jv hj =>
          simp only at hje
          exact Ctx.proj_castSucc Δ₂' A ⟨jv, by omega⟩
      change (Ctx.proj (k := (k₁ + k₂') + 1) (Fin.castSucc ⟨k₁ + j.val, by omega⟩)
        (((Δ₁ ++ Δ₂').snoc A).castEnd (congrArg (· + 1) (Nat.add_assoc n k₁ k₂')))).rename
        (Fin.cast (Nat.add_assoc n k₁ j.val).symm) = Ctx.proj j (Δ₂'.snoc A)
      rw [hcast, Ctx.proj_castSucc, h2]
      exact ih Δ₁ Δ₂' ⟨j.val, by omega⟩

private theorem ctx_castEnd_take_eq_cv {ζ : Sigs} {ℓ n d₁ d₂ : Nat} (hd : d₁ = d₂)
    (Δ : Ctx ζ ℓ n (n + d₁)) (k : Nat) (hk : k ≤ d₂) :
    Ctx.take (Δ.castEnd (congrArg (n + ·) hd) : Ctx ζ ℓ n (n + d₂)) k hk = Δ.take k (by omega) := by
  subst hd; rfl

private theorem ctx_castEnd_proj_eq_cv {ζ : Sigs} {ℓ n d₁ d₂ : Nat} (hd : d₁ = d₂)
    (Δ : Ctx ζ ℓ n (n + d₁)) (j : Fin d₂) :
    Ctx.proj j (Δ.castEnd (congrArg (n + ·) hd) : Ctx ζ ℓ n (n + d₂)) = Δ.proj (j.cast hd.symm) := by
  subst hd; rfl

private theorem ctx_castEnd_pi_cv {ζ : Sigs} {ℓ a b₁ b₂ : Nat} (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a b₁) (e : Expr ζ ℓ b₁) :
    Ctx.pi (e.rename (Fin.cast hb)) (Δ.castEnd hb) = Ctx.pi e Δ := by
  subst hb
  have hid : (Fin.cast (rfl : b₁ = b₁) : Ren b₁ b₁) = Ren.id := rfl
  rw [hid, Expr.rename_id]
  rfl

private theorem reads_ofCtx_ctxEquiv_cv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup)
    {n : Nat} {Γ₁ Γ₂ : Ctx ζ ps.length 0 n} {φ : Nat → Option (Var n)}
    {t : Term} {e T : Expr ζ ps.length n}
    (hΓ₁ : E[Γ₁] ⊢ ok) (hΓ₂ : E[Γ₂] ⊢ ok) (heq : CtxEquiv E Γ₁ Γ₂)
    (hr : Reads E .all ρ ps hnd (.ofCtx Γ₁) φ t e) (hty : E[Γ₁] ⊢ e : T) :
    Reads E .all ρ ps hnd (.ofCtx Γ₂) φ t e :=
  reads_ctxEquiv hE hnd
    (by rw [localTele_ofCtx_toCtx]; exact hΓ₁)
    (by rw [localTele_ofCtx_toCtx]; exact hΓ₂)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact heq)
    (fun v => ⟨_, by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; exact hΓ₁.var v⟩)
    hr
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty)

/-- Two telescopes and bodies reading the exact same `(bs, z)` over equivalent base contexts
`CtxEquiv E Γ₁ Γ₂` yield equivalent extended contexts and `TypeEq`-convertible `Ctx.pi` types. -/
private theorem reads_same_tele_defeq_cv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n : Nat} {Γ₁ Γ₂ : Ctx ζ ps.length 0 n} (heq₀ : CtxEquiv E Γ₁ Γ₂)
    {xs : List Nat} {bs : List OpenBinderT} {z : OpenTerm}
    {Δ₁ Δ₂ : Ctx ζ ps.length n (n + bs.length)}
    {e₁ e₂ : Expr ζ ps.length (n + bs.length)} {u₁ u₂ : Level ps.length}
    (hΓ₁ : E[Γ₁ ++ Δ₁] ⊢ ok) (hΓ₂ : E[Γ₂ ++ Δ₂] ⊢ ok)
    (hty₁ : E[Γ₁ ++ Δ₁] ⊢ e₁ : .sort u₁) (hty₂ : E[Γ₂ ++ Δ₂] ⊢ e₂ : .sort u₂)
    (hr₁_bs : ∀ j : Fin bs.length,
      Reads E .all ρ ps hnd (.ofCtx (Γ₁ ++ Δ₁.take j.val (Nat.le_of_lt j.isLt)))
        (localMapT (xs ++ (bs.take j.val).map Prod.fst) (n + j.val))
        (OpenTerm.close priv (bs[j]).2) (Δ₁.proj j))
    (hr₂_bs : ∀ j : Fin bs.length,
      Reads E .all ρ ps hnd (.ofCtx (Γ₂ ++ Δ₂.take j.val (Nat.le_of_lt j.isLt)))
        (localMapT (xs ++ (bs.take j.val).map Prod.fst) (n + j.val))
        (OpenTerm.close priv (bs[j]).2) (Δ₂.proj j))
    (hr₁_z : Reads E .all ρ ps hnd (.ofCtx (Γ₁ ++ Δ₁))
      (localMapT (xs ++ bs.map Prod.fst) (n + bs.length)) (OpenTerm.close priv z) e₁)
    (hr₂_z : Reads E .all ρ ps hnd (.ofCtx (Γ₂ ++ Δ₂))
      (localMapT (xs ++ bs.map Prod.fst) (n + bs.length)) (OpenTerm.close priv z) e₂) :
    CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) ∧
    (E[Γ₁ ++ Δ₁] ⊢ e₁ ≡ e₂ typ) ∧
    (E[Γ₁] ⊢ Ctx.pi e₁ Δ₁ ≡ Ctx.pi e₂ Δ₂ typ) := by
  have hgo : ∀ (k : Nat) (hk : k ≤ bs.length),
      CtxEquiv E (Γ₁ ++ Δ₁.take k hk) (Γ₂ ++ Δ₂.take k hk) := by
    intro k; induction k with
    | zero => intro _; simpa [Ctx.take_zero] using heq₀
    | succ k' ih =>
      intro hk
      have hk' : k' < bs.length := hk
      have heq_k := ih (Nat.le_of_lt hk')
      rw [Ctx.take_succ, Ctx.take_succ]
      apply CtxEquiv.snoc heq_k
      obtain ⟨uA, hA₁⟩ := ctx_wf_proj_ty_cv hΓ₁ ⟨k', hk'⟩
      obtain ⟨uA₂, hA₂⟩ := ctx_wf_proj_ty_cv hΓ₂ ⟨k', hk'⟩
      have hΓk₁ : E[Γ₁ ++ Δ₁.take k' (Nat.le_of_lt hk')] ⊢ ok :=
        ctx_wf_take_cv hΓ₁ k' (Nat.le_of_lt hk')
      have hΓk₂ : E[Γ₂ ++ Δ₂.take k' (Nat.le_of_lt hk')] ⊢ ok :=
        ctx_wf_take_cv hΓ₂ k' (Nat.le_of_lt hk')
      have hdeq := reads_unique_defeq_gen hE hΓk₁
        (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓk₁)
        (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓk₁)
        (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
        (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
        (hr₁_bs ⟨k', hk'⟩) (reads_ofCtx_ctxEquiv_cv hE hnd hΓk₂ hΓk₁ (ctxEquiv_symm heq_k) (hr₂_bs ⟨k', hk'⟩) hA₂)
        (by rw [localTele_ofCtx_letSubst, Expr.subst_id]; exact hA₁)
      simp only [localTele_ofCtx_letSubst, Expr.subst_id] at hdeq
      exact .single ⟨uA, hdeq⟩
  have heq_full : CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) := by
    have h := hgo bs.length le_rfl
    rwa [Ctx.take_full, Ctx.take_full] at h
  have hdeq_z := reads_unique_defeq_gen hE hΓ₁
    (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓ₁)
    (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓ₁)
    (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
    (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
    hr₁_z (reads_ofCtx_ctxEquiv_cv hE hnd hΓ₂ hΓ₁ (ctxEquiv_symm heq_full) hr₂_z hty₂)
    (by rw [localTele_ofCtx_letSubst, Expr.subst_id]; exact hty₁)
  simp only [localTele_ofCtx_letSubst, Expr.subst_id] at hdeq_z
  have hteq_z : E[Γ₁ ++ Δ₁] ⊢ e₁ ≡ e₂ typ := .single ⟨u₁, hdeq_z⟩
  have hpi : ∀ {m : Nat} {Δa Δb : Ctx ζ ps.length n (n + m)} {B₁ B₂ : Expr ζ ps.length (n + m)},
      (E[Γ₁ ++ Δa] ⊢ ok) → (E[Γ₂ ++ Δb] ⊢ ok) →
      CtxEquiv E (Γ₁ ++ Δa) (Γ₂ ++ Δb) →
      (E[Γ₁ ++ Δa] ⊢ B₁ ≡ B₂ typ) →
      (E[Γ₁] ⊢ Ctx.pi B₁ Δa ≡ Ctx.pi B₂ Δb typ) := by
    intro m; induction m with
    | zero =>
      intro Δa Δb B₁ B₂ _ _ _ hB
      have ha := tele_nil_eq_cv Δa; subst ha
      have hb := tele_nil_eq_cv Δb; subst hb
      exact hB
    | succ m' ih =>
      intro Δa Δb B₁ B₂ hWa hWb heq hB
      obtain ⟨Δa', Aa, rfl⟩ := tele_snoc_exists_cv Δa (Nat.le_add_right _ _)
      obtain ⟨Δb', Ab, rfl⟩ := tele_snoc_exists_cv Δb (Nat.le_add_right _ _)
      cases heq with
      | snoc hprev hA =>
        cases hWa with
        | snoc hWa' hA1w =>
          obtain ⟨uA1, hA1⟩ := hA1w
          cases hWb with
          | snoc hWb' _ =>
            have hpart1 : E[Γ₁ ++ Δa'] ⊢ .forallE Aa B₁ ≡ .forallE Aa B₂ typ := by
              induction hB with
              | single h =>
                obtain ⟨u, hu⟩ := h
                exact Relation.TransGen.single ⟨.imax uA1 u, Defeq.forallEDF hA1 hu hu⟩
              | tail _ h ihB =>
                obtain ⟨u, hu⟩ := h
                exact ihB.trans (Relation.TransGen.single ⟨.imax uA1 u, Defeq.forallEDF hA1 hu hu⟩)
            have ⟨uB2, hB2⟩ : ∃ uB2, E[(Γ₁ ++ Δa').snoc Aa] ⊢ B₂ : .sort uB2 := by
              cases hB with
              | single h => obtain ⟨u, hu⟩ := h; exact ⟨u, hu.right⟩
              | tail _ h => obtain ⟨u, hu⟩ := h; exact ⟨u, hu.right⟩
            have hpart2 : E[Γ₁ ++ Δa'] ⊢ .forallE Aa B₂ ≡ .forallE Ab B₂ typ := by
              have hgo : ∀ {X Y : Expr ζ ps.length (n + m')},
                  (E[Γ₁ ++ Δa'] ⊢ X ≡ Y typ) →
                  (E[(Γ₁ ++ Δa').snoc X] ⊢ B₂ : .sort uB2) →
                  (E[Γ₁ ++ Δa'] ⊢ .forallE X B₂ ≡ .forallE Y B₂ typ) ∧
                  (E[(Γ₁ ++ Δa').snoc Y] ⊢ B₂ : .sort uB2) := by
                intro X Y hXY
                induction hXY with
                | single h =>
                  intro hBX
                  obtain ⟨uX, huX⟩ := h
                  have hBY : E[(Γ₁ ++ Δa').snoc _] ⊢ B₂ : .sort uB2 :=
                    ctxEquiv_toRight (CtxEquiv.snoc (ctxEquiv_refl hWa') (Relation.TransGen.single ⟨uX, huX⟩)) hBX
                  exact ⟨Relation.TransGen.single ⟨.imax uX uB2, Defeq.forallEDF huX hBX hBY⟩, hBY⟩
                | tail _ h ihXY =>
                  intro hBX
                  obtain ⟨h1, hBM⟩ := ihXY hBX
                  obtain ⟨uM, huM⟩ := h
                  have hBY : E[(Γ₁ ++ Δa').snoc _] ⊢ B₂ : .sort uB2 :=
                    ctxEquiv_toRight (CtxEquiv.snoc (ctxEquiv_refl hWa') (Relation.TransGen.single ⟨uM, huM⟩)) hBM
                  exact ⟨h1.trans (Relation.TransGen.single ⟨.imax uM uB2, Defeq.forallEDF huM hBM hBY⟩), hBY⟩
              exact (hgo hA hB2).1
            exact ih hWa' hWb' hprev (hpart1.trans hpart2)
  exact ⟨heq_full, hteq_z, hpi hΓ₁ hΓ₂ heq_full hteq_z⟩

/-- When `(ev.ordBefore m₁).length = (ev.ordBefore m₂).length` with `m₁ ≤ m₂`, every field in
`[m₁, m₂)` is recursive, so `ordCtx P ev m₂` is a cast of `ordCtx P ev m₁`. -/
private theorem ordCtx_const_of_len_eq_cv (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j)
    {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) (hm₁ : m₁ ≤ ev.nf) (hm₂ : m₂ ≤ ev.nf)
    (hlen : (ev.ordBefore m₁).length = (ev.ordBefore m₂).length) :
    ordCtx P ev m₂ hm₂ = (ordCtx P ev m₁ hm₁).castEnd (congrArg (fe.np + ·) hlen) := by
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := by omega
    subst h0; rfl
  | succ m' ih =>
    by_cases heq : m₁ = m' + 1
    · subst heq; rfl
    · have hle' : m₁ ≤ m' := by omega
      have hm' : m' ≤ ev.nf := Nat.le_of_succ_le hm₂
      have hmono1 : (ev.ordBefore m₁).length ≤ (ev.ordBefore m').length :=
        ordBefore_mono_len_cv ev hle'
      have hsucc := ev.ordBefore_succ ⟨m', hm₂⟩
      change (ev.ordBefore (m' + 1)).length =
        (ev.ordBefore m').length + if ev.isRec ⟨m', hm₂⟩ then 0 else 1 at hsucc
      have hrec : ev.isRec ⟨m', hm₂⟩ = true := by
        cases hr : ev.isRec ⟨m', hm₂⟩
        · rw [hr] at hsucc; simp at hsucc; omega
        · rfl
      have hlen' : (ev.ordBefore m₁).length = (ev.ordBefore m').length := by
        rw [hrec] at hsucc; simp at hsucc; omega
      have hih := ih hle' hm' hlen'
      conv_lhs => unfold ordCtx
      dsimp only
      split
      · next O _ hEx =>
        simp [CtorEv.isRec, hEx] at hrec
      · next _ _ _ _ _ _ hEx =>
        rw [hih, tele_castEnd_trans_cv]

/-- `nonChildBefore` at `k + 1` appends `k` iff `auxIsChild ... ⟨k, hk⟩ = false`. -/
private theorem nonChildBefore_succ_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k < ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    nonChildBefore bev a c (k + 1) hk =
      (nonChildBefore bev a c k (Nat.le_of_lt hk)).map (·.castSucc) ++
        if auxIsChild P b syn bev a c ⟨k, hk⟩ = false then [⟨k, Nat.lt_succ_self k⟩] else [] := by
  unfold nonChildBefore
  rw [List.finRange_succ_last, List.filter_append, List.filter_map]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  have hlast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := rfl
  rw [hlast]
  cases h : auxIsChild P b syn bev a c ⟨k, hk⟩ <;> simp [Fin.last]

/-- `ordCut` strictly increases from `k` to `k + 1`. -/
private theorem ordCut_lt_succ_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (hprov : P.Provenance) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k < ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    ordCut bev a c k (Nat.le_of_lt hk) < ordCut bev a c (k + 1) hk := by
  unfold ordCut
  rw [dite_eq_left hk]
  split
  · next hk1 =>
    obtain ⟨inst⟩ := hprov (bev.entry a).η (auxEntry_not_seed P b syn bev a)
    exact inst.perm_ord_mono (bev.entryDecor_eq a) (bev.entry a).sort c ⟨k, hk⟩ ⟨k + 1, hk1⟩ (Nat.lt_succ_self k)
  · rw [bev.dims_ctor]
    exact (wr bev a c ⟨k, hk⟩).isLt

/-- Transport `TypeEq` from `defAuxEnv` to `TypeEqNoRec P.E (blockOf P b syn bev)`. -/
private theorem defAux_to_noRec_typeEq_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Nat} {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n}
    {t₁ t₂ : Expr (defAuxSigs P b syn) syn.universes.length n}
    (h : (defAuxEnv P b syn bev)[Γ] ⊢ t₁ ≡ t₂ typ) :
    TypeEqNoRec P.E (blockOf P b syn bev)
      (primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev Γ))
      (primMap P b syn bev (unfoldDefAux P b syn bev t₁))
      (primMap P b syn bev (unfoldDefAux P b syn bev t₂)) := by
  induction h with
  | single h =>
    obtain ⟨u, h⟩ := h
    exact .single ⟨u, defAux_to_noRec hlay h⟩
  | tail _ h2 ih =>
    obtain ⟨u, h2⟩ := h2
    exact ih.trans (.single ⟨u, defAux_to_noRec hlay h2⟩)

/-- `primMap (unfoldDefAux (e.map (baseToDefAux ...).sigs)) = e.map (.step .refl)`. -/
private theorem primMap_unfoldDefAux_base_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ' n : Nat} (e : Expr P.ζ ℓ' n) :
    primMap P b syn bev (unfoldDefAux P b syn bev (e.map (baseToDefAux P b syn bev).sigs)) =
      e.map (.step .refl) := by
  have hpre : (baseToDefAux P b syn bev).sigs =
      (famAxPrefix P.ζ syn.universes.length b.types.length) ≫ (pubToDefAux P b syn bev).sigs :=
    sigsPrefix_eq _ _
  have hcomp : e.map (baseToDefAux P b syn bev).sigs =
      (e.map (famAxPrefix P.ζ syn.universes.length b.types.length)).map (pubToDefAux P b syn bev).sigs := by
    rw [hpre]
    exact ((Expr.functor ℓ' n).map_comp_apply
      (famAxPrefix P.ζ syn.universes.length b.types.length) (pubToDefAux P b syn bev).sigs e)
  rw [hcomp, unfoldDefAux_pub]
  dsimp only [primMap]
  exact axMap_of_prefix _ _ e

/-- `primMap (unfoldDefAux ty_defAux)` equals `(nestedStates ... a).substParams t`. -/
private theorem primMap_unfoldDefAux_substParams_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} (a : Fin syn.registry.length) {k : Nat}
    (t : Expr P.ζ (bev.entry a).J.nlevels ((bev.entry a).J.nparams + k)) :
    let e := bev.entry a
    let ty_defAux :=
      (((t.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d k)).map
        (pubToDefAux P b syn bev).sigs
    primMap P b syn bev (unfoldDefAux P b syn bev ty_defAux) =
      (nestedStates P b syn bev a).substParams t := by
  dsimp only
  rw [unfoldDefAux_pub]
  dsimp only [primMap, NestedState.substParams, NestedState.ofAux, nestedStates]
  rw [← axMap_subst]
  have h1 : axMap Sigs.Prefix.refl.step (primTerm P b syn bev)
      ((t.map (famAxPrefix P.ζ syn.universes.length b.types.length)){(bev.entry a).us}) =
      (t.map (.step .refl)){(bev.entry a).us} := by
    rw [← Expr.map_instL, ← Expr.map_instL, axMap_of_prefix]
  rw [h1]
  congr 1
  have hlift : ∀ (m : Nat) (v : Var ((bev.entry a).J.nparams + m)),
      axMap Sigs.Prefix.refl.step (primTerm P b syn bev) (Subst.liftN (bev.entry a).d m v) =
        Subst.liftN ((blockOf P b syn bev).auxSorts a).params m v := by
    intro m; induction m with
    | zero => intro v; rfl
    | succ m' ih =>
      intro v
      refine Fin.lastCases ?_ ?_ v
      · change axMap Sigs.Prefix.refl.step (primTerm P b syn bev)
            ((Subst.liftN (bev.entry a).d m').lift (Fin.last _)) =
          (Subst.liftN ((blockOf P b syn bev).auxSorts a).params m').lift (Fin.last _)
        rw [Subst.lift_last, Subst.lift_last]; rfl
      · intro w
        change axMap Sigs.Prefix.refl.step (primTerm P b syn bev)
            ((Subst.liftN (bev.entry a).d m').lift w.castSucc) =
          (Subst.liftN ((blockOf P b syn bev).auxSorts a).params m').lift w.castSucc
        have hrhs : (Subst.liftN ((blockOf P b syn bev).auxSorts a).params m').lift w.castSucc =
            (Subst.liftN ((blockOf P b syn bev).auxSorts a).params m' w).wk :=
          Subst.lift_castSucc _ w
        rw [Subst.lift_castSucc, hrhs, Expr.wk, Expr.wk, Expr.wkFrom, Expr.wkFrom, ← axMap_rename, ih w]
  exact funext (hlift k)

theorem ordCut_eq_evPos_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    ordCut bev a c f.val (Nat.le_of_lt f.isLt) = (evPos bev a c f).val := by
  unfold ordCut; rw [dite_eq_left f.isLt]; rfl

set_option maxHeartbeats 800000 in -- reason: combines canonical-walk reading and telescope comparison in both Subcase A and Subcase B
/-- Core §2.2 step: for a non-child ordinary field `f` (`auxIsChild ... f = false`), given that
`ordToDefAuxRen f.val` is well-typed into `defAuxOrdCtx f.val`, the `defAuxEnv`-type `ty_defAux`
converts to `(e₀.rename (ordToDefAuxRen f.val)).map (baseToDefAux ...).sigs`. -/
private theorem aux_ord_nonChild_step_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hprov : P.Provenance) (a : Fin syn.registry.length)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (his : auxIsChild P b syn bev a c f = false)
    (hι_wf :
      (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)] ⊢
        (fun v => .var (ordToDefAuxRen hlay bev hprov a c f.val (Nat.le_of_lt f.isLt) v)) ⊣
        (ordCtx P (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
          (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
          (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt))).map
          (baseToDefAux P b syn bev).sigs)
    (hO : ∃ O hO, (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).exit
      (evPos bev a c f) = .ordinary O hO) :
    let e := bev.entry a
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let e₀ := (collapseExpr P ev (evPos bev a c f).val (evPos bev a c f).isLt.le hO.choose).rename
      (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c f).symm))
    let ty_defAux :=
      ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
        (pubToDefAux P b syn bev).sigs
    (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)] ⊢
      ty_defAux ≡
        (e₀.rename (ordToDefAuxRen hlay bev hprov a c f.val (Nat.le_of_lt f.isLt))).map
          (baseToDefAux P b syn bev).sigs typ := by
  dsimp only
  let e := bev.entry a
  let j := Fin.natAdd b.types.length a
  let c_aux := c.cast (bev.dims_aux_ctors a)
  let g := wr bev a c f
  let g_ev := evPos bev a c f
  let ev := bev.ctor j c_aux
  let fields_b := syn.fields j c_aux
  let args_b := syn.args j c_aux g
  let tail_b := syn.tails j c_aux g
  let t_b := OpenTermH.bindRaw false args_b tail_b
  let Γ_def := defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)
  let ordIds := syn.P.map Prod.fst ++ ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt)
  let ι := ordToDefAuxRen hlay bev hprov a c f.val (Nat.le_of_lt f.isLt)
  let ty_defAux :=
    ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
      (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
      (pubToDefAux P b syn bev).sigs
  have hE_def : EnvWF (defAuxEnv P b syn bev) := defAuxEnv_envWF hlay
  have hdefs_def : DefRowsRead (defAuxEnv P b syn bev) (defAuxRoles P b syn bev) P.rows :=
    defAuxEnv_defRowsRead
  have hgB : GadgetsOK P.rows syn.unaryGadgets syn.binaryGadgets :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΓ_def_wf : (defAuxEnv P b syn bev)[Γ_def] ⊢ ok :=
    defAuxOrdCtx_wf (bev := bev) a c f.val (Nat.le_of_lt f.isLt)
  have hnp : syn.P.length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq; omega
  have hordIds_len : ordIds.length = bev.fe.np + f.val := by
    simp only [ordIds, List.length_append, List.length_map, ordIdsOfEntry_length, hnp]
  have hP_ordIds : ∀ q : Fin bev.fe.np,
      ordIds[q.val]'(by omega) = (syn.P[q.val]'(by omega)).1 := by
    intro q
    have hq_lt : q.val < (syn.P.map Prod.fst).length := by simp only [List.length_map, hnp]; exact q.isLt
    change (syn.P.map Prod.fst ++ ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt))[q.val]'(by
      simp only [List.length_append, List.length_map, ordIdsOfEntry_length, hnp]; omega) = _
    rw [List.getElem_append_left hq_lt, List.getElem_map]
  have hparam_def := defAux_paramWF_ordCtx (bev := bev) a c f.val (Nat.le_of_lt f.isLt) (m := 0) (Δ := .nil) hΓ_def_wf
  -- `ordCut f.val = g_ev.val = g.val`
  have hcutEq : ordCut bev a c f.val (Nat.le_of_lt f.isLt) = g_ev.val := by
    unfold ordCut; rw [dite_eq_left f.isLt]; rfl
  -- `syn.exits j c_aux g = .ordinary` from `his`
  have hsynOrd : syn.exits j c_aux g = .ordinary := by
    unfold auxIsChild at his
    cases hx : syn.exits j c_aux g with
    | ordinary => rfl
    | recursive _ _ => rw [hx] at his; simp at his
  -- Extract `ev.exit g_ev = .ordinary O hO_conv` and `ExitReadsT`
  let O := hO.choose
  have hO_ex : ev.exit g_ev = .ordinary O hO.choose_spec.choose := hO.choose_spec.choose_spec
  have hrO : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g_ev.val g_ev.isLt.le))
      (localMapT (syn.P.map Prod.fst ++ (fields_b.take g_ev.val).map Prod.fst) (bev.fe.np + g_ev.val))
      (OpenTerm.close bev.priv t_b) O := by
    have hE := bev.reads.2.2.1 j c_aux g
    dsimp only at hE
    rw [hsynOrd] at hE
    have hO_ex' : (bev.ctor j c_aux).exit ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ =
        .ordinary O hO.choose_spec.choose := hO_ex
    rw [hO_ex'] at hE
    exact hE.1
  have hO_ty : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g_ev.val g_ev.isLt.le] ⊢ O : .sort (ev.u g_ev) :=
    hO.choose_spec.choose.right
  -- Field walk on `b` at `g` and its cleanliness / closedness / nodup
  have hopenB := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c_aux
  have hwalkB := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c_aux g
  have hwalkOrd := hwalkB.2.1
  rw [hsynOrd] at hwalkOrd
  have hargs_clean := fieldWalkT_clean_cv hwalkB.1
  have havPrivB := syn_ctor_avoidsPriv P b syn bev hlay j c_aux
  have hdomB_cl : (fields_b[g]).2.ClosedAt 0 := hopenB.2.2.2.2.2.2.1 _ (List.getElem_mem g.isLt)
  obtain ⟨bs_b, tail_b_c, hcw_b, hbs_b_lvl, htail_b_lvl⟩ :=
    fieldWalkT_to_canonWalk hwalkB.1 (openTermH_lvlMapEq_refl _)
  have ⟨hbs_b_cl, htail_bc_cl⟩ := canonWalk_closedAt_cv pred_defRows_closedAt_cv hcw_b hdomB_cl
  have hargs_b_cl : ∀ p ∈ args_b, p.2.ClosedAt 0 := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hlen : bs_b.length = args_b.length := hbs_b_lvl.length_eq
    have hk' : k < bs_b.length := by omega
    have hlvl := ((List.forall₂_iff_get.mp hbs_b_lvl).2 k hk' hk).2
    exact openTerm_lvlMapEq_closedAt_cv hlvl (hbs_b_cl _ (List.getElem_mem hk'))
  have htail_b_cl : tail_b.ClosedAt 0 := openTerm_lvlMapEq_closedAt_cv htail_b_lvl htail_bc_cl
  have htb_cl : t_b.ClosedAt 0 := openTerm_closedAt_bindRaw hargs_b_cl htail_b_cl
  have htb_avPriv : t_b.AvoidsPriv bev.priv :=
    avoidsPriv_bindRaw (fun p hp => (havPrivB.2.2.2 g).1 p hp) (havPrivB.2.2.2 g).2.1
  have htb_avoid : OpenTerm.mentions (blockActiveHeads b syn.registry) t_b = false :=
    openTerm_mentions_bindRaw_false (fun p hp => (hargs_clean p hp).1) hwalkOrd.1
  have htb_indep : ∀ x ∈ recIdsBeforeT fields_b (syn.exits j c_aux) g_ev.val, t_b.freeIn x = false := by
    intro x hx
    exact openTerm_freeIn_bindRaw_false (fun p hp => (hargs_clean p hp).2 x hx) (hwalkOrd.2 x hx)
  have hnd_takeB : (syn.P.map Prod.fst ++ (fields_b.take g_ev.val).map Prod.fst).Nodup := by
    have hsub : List.Sublist (syn.P.map Prod.fst ++ (fields_b.take g_ev.val).map Prod.fst)
        (syn.P.map Prod.fst ++ fields_b.map Prod.fst) :=
      List.Sublist.append (List.Sublist.refl _) ((List.take_sublist _ _).map _)
    exact hopenB.2.2.2.2.1.sublist hsub
  -- Collapse `hrO` to `P.E[ordCtx P ev g_ev.val _]`
  let e₀ := collapseExpr P ev g_ev.val g_ev.isLt.le O
  have hr_e0 : Reads P.E .all P.ρ syn.universes bev.universes_nodup
      (.ofCtx (ordCtx P ev g_ev.val g_ev.isLt.le))
      (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux g_ev.val)
        (bev.fe.np + (ev.ordBefore g_ev.val).length))
      (OpenTerm.close bev.priv t_b) e₀ := by
    have h := reads_collapse_ord hlay bev j c_aux g_ev.val g_ev.isLt.le
      (k := 0) (Δ := .nil) .nil (extraIds := []) rfl (by simpa using hnd_takeB)
      htb_cl htb_avPriv htb_avoid htb_indep
      (by simpa using hrO) (by simpa using hO_ty)
    simpa [collapseExpr, collapseTele, Subst.liftN, e₀] using h
  have hty_e0 : P.E[ordCtx P ev g_ev.val g_ev.isLt.le] ⊢ e₀ : .sort (ev.u g_ev) :=
    collapse_defeq P ev g_ev.val g_ev.isLt.le hO_ty
  -- Move `hr_e0` and `hty_e0` across `hcutEq` into `defAuxEnv[Γ_def]` along `ι`
  have hordCtx_wf : P.E[ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
      (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt))] ⊢ ok :=
    (collapseSubst_wf P ev _ _).1
  let e₀_cut := e₀.rename
    (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c f).symm))
  let e_def := (e₀_cut.rename ι).map (baseToDefAux P b syn bev).sigs
  have hr_edef_tb : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup (.ofCtx Γ_def)
      (localMapT ordIds (bev.fe.np + f.val)) (OpenTerm.close bev.priv t_b) e_def ∧
      ((defAuxEnv P b syn bev)[Γ_def] ⊢ e_def : .sort (ev.u g_ev)) := by
    have htr0 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ ≤ ev.nf) (h2 : m₂ ≤ ev.nf)
        (x : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length)),
        Reads P.E .all P.ρ syn.universes bev.universes_nodup
          (.ofCtx (ordCtx P ev m₁ h1))
          (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux m₁)
            (bev.fe.np + (ev.ordBefore m₁).length))
          (OpenTerm.close bev.priv t_b) x →
        (P.E[ordCtx P ev m₁ h1] ⊢ x : .sort (ev.u g_ev)) →
        Reads P.E .all P.ρ syn.universes bev.universes_nodup
          (.ofCtx (ordCtx P ev m₂ h2))
          (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux m₂)
            (bev.fe.np + (ev.ordBefore m₂).length))
          (OpenTerm.close bev.priv t_b)
          (x.rename (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm))) ∧
        (P.E[ordCtx P ev m₂ h2] ⊢
          x.rename (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) : .sort (ev.u g_ev)) := by
      intro m₁ m₂ hm h1 h2 x hr ht; subst hm
      have hid : (Fin.cast (rfl : bev.fe.np + (ev.ordBefore m₁).length = bev.fe.np + (ev.ordBefore m₁).length) :
          Ren _ _) = Ren.id := rfl
      rw [hid, Expr.rename_id]; exact ⟨hr, ht⟩
    obtain ⟨hr_cut, hty_cut⟩ :=
      htr0 (ordCut_eq_evPos_cv bev a c f).symm g_ev.isLt.le
        (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) e₀ hr_e0 hty_e0
    have hr1 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup
        (.ofCtx ((ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
          (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt))).map (baseToDefAux P b syn bev).sigs))
        (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c f.val (Nat.le_of_lt f.isLt)))
          (bev.fe.np + (ev.ordBefore (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length))
        (OpenTerm.close bev.priv t_b) (e₀_cut.map (baseToDefAux P b syn bev).sigs) := by
      rw [← localTeleMap_ofCtx_cv]
      exact Reads.map (baseToDefAux_extends P b syn bev) hr_cut
    have hty1 : (defAuxEnv P b syn bev)[(ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
          (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt))).map (baseToDefAux P b syn bev).sigs] ⊢
        e₀_cut.map (baseToDefAux P b syn bev).sigs : .sort (ev.u g_ev) :=
      hty_cut.map (baseToDefAux P b syn bev)
    have hclClose : (OpenTerm.close bev.priv t_b).toOpen.ClosedAt 0 :=
      term_toOpen_closedAt (openTerm_close_closedAt bev.priv htb_cl)
    have hr2 := reads_rename_ofCtx hE_def ι hclClose (hordCtx_wf.map (baseToDefAux P b syn bev))
      hι_wf (ordToDefAuxRen_localMapT hlay bev hprov a c f.val (Nat.le_of_lt f.isLt)) hr1 hty1
    rw [← Expr.map_rename] at hr2
    have hty2 : (defAuxEnv P b syn bev)[Γ_def] ⊢ e_def : .sort (ev.u g_ev) := by
      have hsub := hty1.substitution hι_wf
      have hsr : (e₀_cut.map (baseToDefAux P b syn bev).sigs).subst (fun w => .var (ι w)) =
          (e₀_cut.map (baseToDefAux P b syn bev).sigs).rename ι := by
        have h1 := Expr.rename_subst (Subst.id (ζ := defAuxSigs P b syn) (ℓ := syn.universes.length) (n := bev.fe.np + f.val))
          ι (e₀_cut.map (baseToDefAux P b syn bev).sigs)
        rw [Expr.subst_id] at h1; exact h1.symm
      rw [hsr, ← Expr.map_rename] at hsub
      exact hsub
    exact ⟨hr2, hty2⟩
  -- Bridge `t_b` to `t_b_c := bindRaw false bs_b tail_b_c` via `reads_lvlMapEq_exists`
  let t_b_c := OpenTermH.bindRaw false bs_b tail_b_c
  have htbc_lvlEq : OpenTermH.LvlMapEq t_b t_b_c := by
    have hrev : List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) args_b bs_b := by
      have hgo : ∀ {xs ys : List OpenBinderT},
          List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) xs ys →
          List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) ys xs := by
        intro xs ys h; induction h with
        | nil => exact .nil
        | cons h1 _ ih => exact .cons ⟨h1.1.symm, openTermH_lvlMapEq_symm h1.2⟩ ih
      exact hgo hbs_b_lvl
    exact openTerm_lvlMapEq_bindRaw_cv hrev (openTermH_lvlMapEq_symm htail_b_lvl)
  have hdomB_lvl : Term.LevelsIn syn.universes (OpenTerm.close bev.priv (fields_b[g]).2) :=
    reads_levelsIn_cv (bev.reads.2.1 j c_aux g).1.1
  have ⟨hbsB_lvlIn, htailBc_lvlIn⟩ := canonWalk_levelsIn_cv
    (fun r hr v hints hk hu hp => (pred_defRows_specOrigin_cv bev r hr v hints hk hu hp).2.2.1) hcw_b hdomB_lvl
  have htbc_lvlIn : Term.LevelsIn syn.universes (OpenTerm.close bev.priv t_b_c) :=
    openTerm_levelsIn_bindRaw_cv hbsB_lvlIn htailBc_lvlIn
  have hr_edef_tbc : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup (.ofCtx Γ_def)
      (localMapT ordIds (bev.fe.np + f.val)) (OpenTerm.close bev.priv t_b_c) e_def :=
    reads_lvlMapEq_exists bev.universes_nodup htbc_lvlEq htbc_lvlIn hr_edef_tb.1
  -- Invert `hr_edef_tbc` via `reads_bindRaw_inv` to get `Δ_b, e_tail_bc`
  have hnd_ord_bsb : (ordIds ++ bs_b.map Prod.fst).Nodup := by
    have hfstEq : bs_b.map Prod.fst = args_b.map Prod.fst := by
      apply List.ext_getElem (by simp only [List.length_map]; exact hbs_b_lvl.length_eq)
      intro i h1 h2; simp only [List.getElem_map]
      exact ((List.forall₂_iff_get.mp hbs_b_lvl).2 i (by simp only [List.length_map] at h1; exact h1)
        (by simp only [List.length_map] at h2; exact h2)).1
    rw [hfstEq]
    have hnd_full_b : (syn.P.map Prod.fst ++ (fields_b.take g.val).map Prod.fst ++ args_b.map Prod.fst).Nodup :=
      hwalkB.2.2.1
    rw [List.nodup_append]
    refine ⟨ordIdsOfEntry_sublist_take hlay bev hprov a c f.val (Nat.le_of_lt f.isLt),
      (List.nodup_append.mp hnd_full_b).2.1, fun x hx y hy => ?_⟩
    apply (List.nodup_append.mp hnd_full_b).2.2 x _ y hy
    rcases List.mem_append.mp hx with hxP | hxOrd
    · exact List.mem_append_left _ hxP
    · apply List.mem_append_right
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxOrd
      have hi_f : i < f.val := by simp only [ordIdsOfEntry, List.length_map, List.length_finRange] at hi; exact hi
      obtain ⟨inst⟩ := hprov e.η (auxEntry_not_seed P b syn bev a)
      have hmono := inst.perm_ord_mono (bev.entryDecor_eq a) e.sort c ⟨i, Nat.lt_trans hi_f f.isLt⟩ f hi_f
      simp only [ordIdsOfEntry, List.getElem_map, List.getElem_finRange]
      have hlt_take : (wr bev a c ⟨i, Nat.lt_trans hi_f f.isLt⟩).val < (fields_b.take g.val).length := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt g.isLt)]; exact hmono
      exact List.mem_map.mpr ⟨fields_b[(wr bev a c ⟨i, Nat.lt_trans hi_f f.isLt⟩).val], by
        rw [← List.getElem_take (h := hlt_take)]; exact List.getElem_mem hlt_take, rfl⟩
  obtain ⟨Δ_b, e_tail_bc, u_bc, hpi_b_eq, hΓ_b, hty_bc, hdoms_b, hrtail_bc⟩ :=
    reads_bindRaw_inv hordIds_len hnd_ord_bsb hΓ_def_wf hbs_b_cl htail_bc_cl hr_edef_tbc hr_edef_tb.2
  -- Now invoke §2.1 `aux_ord_walk_setup`!
  obtain ⟨s_0, bs_s0, tail_s0, uK, bK_g, Δ_s0, e_tail_s0, u_tail,
    hgK, hPR0, hcw_s0, hids_bs, hnd_ord_bs0, hs0_lvl, hΓ_s0, hty_s0, hdoms_s0, hrtail_s0, hpi_conv⟩ :=
    aux_ord_walk_setup hlay bev hprov a c f
  have ⟨hregClosed, hregFormer⟩ := reg_closed_and_former_cv hlay bev
  have hs0_cl : s_0.ClosedAt 0 :=
    partialRepl_closedAt_bwd_cv (fun a' p hp => (hregClosed a' p hp).1) hPR0 hdomB_cl
  have ⟨hbs_s0_cl, htail_s0_cl⟩ := canonWalk_closedAt_cv pred_defRows_closedAt_cv hcw_s0 hs0_cl
  have hids_canon : ∀ k (hk1 : k < bs_s0.length) (hk2 : k < bs_b.length),
      (bs_s0[k]'hk1).1 = (bs_b[k]'hk2).1 := by
    intro k hk1 hk2
    have hlen : bs_b.length = args_b.length := hbs_b_lvl.length_eq
    have hk2' : k < args_b.length := by omega
    have heq1 := hids_bs k hk1 hk2'
    have heq2 := ((List.forall₂_iff_get.mp hbs_b_lvl).2 k hk2 hk2').1
    exact heq1.trans heq2.symm
  -- Compare `hcw_s0` vs `hcw_b` via `canonWalk_partialRepl_compare`!
  rcases canonWalk_partialRepl_compare P.denotes.nodup hregClosed hregFormer hcw_s0 hcw_b hPR0 hids_canon with
    ⟨bs_b1, bs_b2, b_m, hbsp, hm, hpr_m, hcw_b2⟩ |
    ⟨bs_s1, bs_s2, s_j, hssp, hm, hpr_j, hcw_s2, _⟩
  · -- **Subcase A:** `bs_b = bs_b1 ++ bs_b2`, `MatchedBinder bs_s0 bs_b1`, `PartialRepl tail_s0 b_m`,
    -- `CanonWalk b_m bs_b2 tail_b_c`
    have hlen_b1 : bs_b1.length = bs_s0.length := hm.length_eq.symm
    have hlen_bsb : bs_b.length = bs_s0.length + bs_b2.length := by
      rw [hbsp, List.length_append, hlen_b1]
    have hcast_eq : bev.fe.np + f.val + bs_b.length = bev.fe.np + f.val + bs_s0.length + bs_b2.length := by
      omega
    obtain ⟨Δ_b1, Δ_b2, hΔb_split⟩ := ctx_split_cv (Δ_b.castEnd hcast_eq)
    have hΓ_b_split : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1 ++ Δ_b2] ⊢ ok := by
      rw [Tele.append_assoc, ← hΔb_split]
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁),
          (defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ ok →
          (defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd h] ⊢ ok := by
        intro _ _ h _ hwf; subst h; exact hwf
      exact hgo hcast_eq Δ_b hΓ_b
    have hΓ_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢ ok := by
      have h := ctx_wf_take_cv hΓ_b_split 0 (Nat.zero_le _)
      simpa [Ctx.take_zero] using h
    have hnd_ord_bsb1 : (ordIds ++ bs_b1.map Prod.fst).Nodup := by
      rw [hbsp, List.map_append] at hnd_ord_bsb
      exact hnd_ord_bsb.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_append_left _ _))
    have hbs_b1_cl : ∀ p ∈ bs_b1, p.2.ClosedAt 0 := fun p hp =>
      hbs_b_cl p (hbsp ▸ List.mem_append_left _ hp)
    have hdoms_b1 : ∀ k : Fin bs_b1.length,
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ_def ++ Δ_b1.take k.val (Nat.le_of_lt (by omega))))
          (localMapT (ordIds ++ (bs_b1.take k.val).map Prod.fst) (bev.fe.np + f.val + k.val))
          (OpenTerm.close bev.priv (bs_b1[k]).2) (Δ_b1.proj (k.cast hlen_b1)) := by
      intro k
      have hk_b : k.val < bs_b.length := by omega
      have hrk := hdoms_b ⟨k.val, hk_b⟩
      have htake_bs : bs_b.take k.val = bs_b1.take k.val := by
        rw [hbsp, List.take_append_of_le_length (by omega)]
      have hget_bs : bs_b[k.val]'hk_b = bs_b1[k] := by
        simp only [hbsp, Fin.getElem_fin, List.getElem_append_left k.isLt]
      have htake_Δ : Δ_b.take k.val (Nat.le_of_lt hk_b) = Δ_b1.take k.val (by omega) := by
        have h1 := ctx_castEnd_take_eq_cv hlen_bsb Δ_b k.val (by omega)
        have h2 : (Δ_b.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_bsb) :
            Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
              (bev.fe.np + f.val + (bs_s0.length + bs_b2.length))) =
            (Δ_b1 ++ Δ_b2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_s0.length bs_b2.length) := by
          rw [← hΔb_split, tele_castEnd_trans_cv]
        rw [h2, ctx_take_append_left_cv Δ_b1 Δ_b2 k.val (by omega) (by omega)] at h1
        exact h1.symm
      have hproj_Δ : Δ_b.proj ⟨k.val, hk_b⟩ = Δ_b1.proj (k.cast hlen_b1) := by
        have h1 := ctx_castEnd_proj_eq_cv hlen_bsb Δ_b ⟨k.val, by omega⟩
        have h2 : (Δ_b.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_bsb) :
            Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
              (bev.fe.np + f.val + (bs_s0.length + bs_b2.length))) =
            (Δ_b1 ++ Δ_b2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_s0.length bs_b2.length) := by
          rw [← hΔb_split, tele_castEnd_trans_cv]
        rw [h2] at h1
        exact h1.symm.trans (ctx_proj_append_left_cv Δ_b1 Δ_b2 (k.cast hlen_b1))
      simp only [Fin.getElem_fin] at hrk
      rw [htake_bs, hget_bs, htake_Δ, hproj_Δ] at hrk
      exact hrk
    -- `matchedBinders_defAux_equiv` gives `CtxEquiv (Γ_def ++ Δ_s0) (Γ_def ++ Δ_b1)`!
    have heq_b1 : CtxEquiv (defAuxEnv P b syn bev) (Γ_def ++ Δ_s0) (Γ_def ++ Δ_b1) :=
      matchedBinders_defAux_equiv hlay bev hgK (Nat.le_add_right _ _) hΓ_def_wf hparam_def
        hordIds_len hP_ordIds hm hbs_s0_cl hbs_b1_cl hnd_ord_bsb1 hΓ_s0 hΓ_b1 hdoms_s0 hdoms_b1
    -- Transport `hrtail_s0` and `hty_s0` across `heq_b1` to `Γ_def ++ Δ_b1`
    have hfst_s0_b1 : bs_s0.map Prod.fst = bs_b1.map Prod.fst := by
      apply List.ext_getElem (by simp [hm.length_eq])
      intro i h1 h2; simp only [List.getElem_map]
      exact ((List.forall₂_iff_get.mp hm).2 i (by simpa using h1) (by simpa using h2)).1
    have hrtail_s0_b1 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup (.ofCtx (Γ_def ++ Δ_b1))
        (localMapT (ordIds ++ bs_b1.map Prod.fst) (bev.fe.np + f.val + bs_s0.length))
        (OpenTerm.close bev.priv tail_s0) e_tail_s0 := by
      rw [← hfst_s0_b1]
      exact reads_ofCtx_ctxEquiv_cv hE_def bev.universes_nodup hΓ_s0 hΓ_b1 heq_b1 hrtail_s0 hty_s0
    have hty_s0_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢ e_tail_s0 : .sort u_tail :=
      ctxEquiv_toRight heq_b1 hty_s0
    -- Apply `PartialRepl.reads_exists` to `hpr_m : PartialRepl tail_s0 b_m` in `Γ_def ++ Δ_b1`
    have hP_b1 : ∀ q : Fin bev.fe.np,
        localMapT (ordIds ++ bs_b1.map Prod.fst) (bev.fe.np + f.val + bs_s0.length)
          (syn.P[q.val]'(by omega)).1 = some ⟨q.val, by omega⟩ := by
      intro q
      have hidx : (ordIds ++ bs_b1.map Prod.fst).idxOf? (syn.P[q.val]'(by omega)).1 = some q.val := by
        have hq_lt : q.val < (ordIds ++ bs_b1.map Prod.fst).length := by
          simp only [List.length_append, hordIds_len]; omega
        have hget : (ordIds ++ bs_b1.map Prod.fst)[q.val]'hq_lt = (syn.P[q.val]'(by omega)).1 := by
          rw [List.getElem_append_left (by omega)]
          exact hP_ordIds q
        rw [← hget]
        exact list_idxOf?_eq_of_nodup_getElem_cv hnd_ord_bsb1 hq_lt
      simp only [localMapT, hidx, show q.val < bev.fe.np + f.val + bs_s0.length by omega, ↓reduceDIte]
    have hparam_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
        (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs :=
      defAux_paramWF_ordCtx (bev := bev) a c f.val (Nat.le_of_lt f.isLt) hΓ_b1
    obtain ⟨e_bm, hr_bm, hdeq_bm⟩ := PartialRepl.reads_exists hlay hpr_m
      (by rw [localTele_ofCtx_toCtx]; exact hΓ_b1) (by omega) (by omega) hP_b1
      (fun _ => by rw [localTele_ofCtx_letSubst]; rfl) (by rw [localTele_ofCtx_toCtx]; exact hparam_b1)
      hrtail_s0_b1 (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_s0_b1)
    simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hdeq_bm
    -- Apply `canonWalk_reads_bindRaw` to `hcw_b2 : CanonWalk ... b_m bs_b2 tail_b_c`
    have hbm_cl : b_m.ClosedAt 0 := partialRepl_closedAt_cv hpr_m htail_s0_cl
    have hnd_b1_b2 : ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst).Nodup := by
      simpa only [hbsp, List.map_append, List.append_assoc] using hnd_ord_bsb
    have hlen_ord_b1 : (ordIds ++ bs_b1.map Prod.fst).length = bev.fe.np + f.val + bs_s0.length := by
      simp only [List.length_append, List.length_map, hordIds_len, hlen_b1]
    obtain ⟨_, _, Δ_b2', e_tail_bc', u_bc', hΓ_b2', hty_bc', hdoms_b2', hrtail_bc', _, hdeq_walk⟩ :=
      canonWalk_reads_bindRaw hE_def hdefs_def hgB bev.universes_nodup hcw_b2
        hlen_ord_b1 hnd_b1_b2 hΓ_b1 hbm_cl hr_bm hdeq_bm.right
    -- Compare `(Δ_b2', e_tail_bc')` against `(Δ_b2, e_tail_bc.rename (Fin.cast hcast_eq))` via `reads_same_tele_defeq_cv`
    let e_tail_bc_cast := e_tail_bc.rename (Fin.cast hcast_eq)
    have hty_bc_cast : (defAuxEnv P b syn bev)[(Γ_def ++ Δ_b1) ++ Δ_b2] ⊢ e_tail_bc_cast : .sort u_bc := by
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
          (x : Expr (defAuxSigs P b syn) syn.universes.length m₁),
          ((defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ x : .sort u_bc) →
          ((defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd h] ⊢ x.rename (Fin.cast h) : .sort u_bc) := by
        intro m₁ _ h _ _ ht; subst h
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id]; exact ht
      have h1 := hgo hcast_eq Δ_b e_tail_bc hty_bc
      rwa [hΔb_split, ← Tele.append_assoc] at h1
    have hrtail_bc_cast : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup (.ofCtx ((Γ_def ++ Δ_b1) ++ Δ_b2))
        (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst)
          (bev.fe.np + f.val + bs_s0.length + bs_b2.length))
        (OpenTerm.close bev.priv tail_b_c) e_tail_bc_cast := by
      have hxs_eq : ordIds ++ bs_b.map Prod.fst = (ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst := by
        simp only [ordIds, hbsp, List.map_append, List.append_assoc]
      have hrt0 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ_def ++ Δ_b))
          (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst) (bev.fe.np + f.val + bs_b.length))
          (OpenTerm.close bev.priv tail_b_c) e_tail_bc := by
        rw [← hxs_eq]; exact hrtail_bc
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
          (x : Expr (defAuxSigs P b syn) syn.universes.length m₁) (xs : List Nat),
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ)) (localMapT xs m₁) (OpenTerm.close bev.priv tail_b_c) x →
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ.castEnd h)) (localMapT xs m₂) (OpenTerm.close bev.priv tail_b_c) (x.rename (Fin.cast h)) := by
        intro m₁ _ h _ _ _ hr; subst h
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id]; exact hr
      have h1 := hgo hcast_eq Δ_b e_tail_bc ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst) hrt0
      rwa [hΔb_split, ← Tele.append_assoc] at h1
    have hdoms_b2 : ∀ k : Fin bs_b2.length,
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx ((Γ_def ++ Δ_b1) ++ Δ_b2.take k.val (Nat.le_of_lt k.isLt)))
          (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ (bs_b2.take k.val).map Prod.fst)
            (bev.fe.np + f.val + bs_s0.length + k.val))
          (OpenTerm.close bev.priv (bs_b2[k]).2) (Δ_b2.proj k) := by
      intro k
      have hk_b : bs_s0.length + k.val < bs_b.length := by omega
      have hrk := hdoms_b ⟨bs_s0.length + k.val, hk_b⟩
      simp only [Fin.getElem_fin] at hrk
      have hget_bs : bs_b[bs_s0.length + k.val]'hk_b = bs_b2[k] := by
        simp only [hbsp, List.getElem_append_right (by omega : bs_b1.length ≤ bs_s0.length + k.val),
          hlen_b1, Nat.add_sub_cancel_left]; rfl
      have htake_bs : bs_b.take (bs_s0.length + k.val) = bs_b1 ++ bs_b2.take k.val := by
        rw [hbsp, List.take_append, hlen_b1, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      have hassoc : bev.fe.np + f.val + (bs_s0.length + k.val) = bev.fe.np + f.val + bs_s0.length + k.val :=
        (Nat.add_assoc _ _ _).symm
      rw [hget_bs, htake_bs, List.map_append, ← List.append_assoc] at hrk
      have htr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂)
          (ΔL : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
          (ΔR : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₂)
          (x : Expr (defAuxSigs P b syn) syn.universes.length m₁)
          (y : Expr (defAuxSigs P b syn) syn.universes.length m₂)
          (hΔ : ΔL.castEnd h = ΔR) (hx : x.rename (Fin.cast h) = y),
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ ΔL)) (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ (bs_b2.take k.val).map Prod.fst) m₁)
            (OpenTerm.close bev.priv (bs_b2[k]).2) x →
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ ΔR)) (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ (bs_b2.take k.val).map Prod.fst) m₂)
            (OpenTerm.close bev.priv (bs_b2[k]).2) y := by
        intro m₁ _ h _ _ _ _ hΔ hx hr; subst h; subst hΔ
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id] at hx; subst hx; exact hr
      have hcast_back : (Δ_b.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_bsb) :
          Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
            (bev.fe.np + f.val + (bs_s0.length + bs_b2.length))) =
          (Δ_b1 ++ Δ_b2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_s0.length bs_b2.length) := by
        rw [← hΔb_split, tele_castEnd_trans_cv]
      have hrk' := htr hassoc (Δ_b.take (bs_s0.length + k.val) (Nat.le_of_lt hk_b))
        (Δ_b1 ++ Δ_b2.take k.val (Nat.le_of_lt k.isLt))
        (Δ_b.proj ⟨bs_s0.length + k.val, hk_b⟩) (Δ_b2.proj k)
        (by
          have h1 := ctx_castEnd_take_eq_cv hlen_bsb Δ_b (bs_s0.length + k.val) (by omega)
          rw [hcast_back] at h1
          rw [← h1]
          exact ctx_take_append_right_cv Δ_b1 Δ_b2 k.val (Nat.le_of_lt k.isLt))
        (by
          have h1 := ctx_castEnd_proj_eq_cv hlen_bsb Δ_b ⟨bs_s0.length + k.val, by omega⟩
          rw [hcast_back] at h1
          have h2 := ctx_proj_append_right_cv Δ_b1 Δ_b2 k
          exact (congrArg (Expr.rename (Fin.cast hassoc)) h1.symm).trans h2)
        hrk
      rwa [← Tele.append_assoc] at hrk'
    have ⟨_, _, hpi_b2_eq⟩ := reads_same_tele_defeq_cv hE_def bev.universes_nodup
      (ctxEquiv_refl hΓ_b1) hΓ_b2' hΓ_b_split hty_bc' hty_bc_cast
      hdoms_b2' hdoms_b2 hrtail_bc' hrtail_bc_cast
    -- Chain `e_tail_s0 ≡ e_bm ≡ Ctx.pi e_tail_bc' Δ_b2' ≡ Ctx.pi e_tail_bc_cast Δ_b2 typ` in `Γ_def ++ Δ_b1`
    have htail_conv_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢
        e_tail_s0 ≡ Ctx.pi e_tail_bc_cast Δ_b2 typ :=
      TypeEqR.trans (.single ⟨u_tail, hdeq_bm.trans hdeq_walk⟩) hpi_b2_eq
    have htail_conv_s0 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_s0] ⊢
        e_tail_s0 ≡ Ctx.pi e_tail_bc_cast Δ_b2 typ :=
      typeEq_map_ctx (ctxEquiv_toRight (ctxEquiv_symm heq_b1)) htail_conv_b1
    have hpi_s0_to_b : (defAuxEnv P b syn bev)[Γ_def] ⊢
        Ctx.pi e_tail_s0 Δ_s0 ≡ Ctx.pi (Ctx.pi e_tail_bc_cast Δ_b2) Δ_b1 typ :=
      ctx_pi_typeEq_ctxEquiv_cv hΓ_s0 hΓ_b1 heq_b1 htail_conv_s0
    have hpi_reassoc : Ctx.pi (Ctx.pi e_tail_bc_cast Δ_b2) Δ_b1 = e_def := by
      rw [← ctx_pi_append_cv, ← hΔb_split, ctx_castEnd_pi_cv, ← hpi_b_eq]
    rw [hpi_reassoc] at hpi_s0_to_b
    exact hpi_conv.trans hpi_s0_to_b
  · -- **Subcase B:** `bs_s0 = bs_s1 ++ bs_s2`, `MatchedBinder bs_s1 bs_b`, `PartialRepl s_j tail_b_c`,
    -- `CanonWalk s_j bs_s2 tail_s0`
    -- Since `tail_b` is `Avoid_I` (hence `NoPriv`) and `LvlMapEq tail_b_c tail_b`, `s_j = tail_b_c`!
    have hpriv_none_P : ∀ x : Nat, P.ρ.coord (bev.priv x) = none := fun x =>
      coord_none_of_not_mem_rows P (bev.priv_fresh x).1
    have hnoPriv_tb : OpenTerm.NoPriv t_b := noPriv_of_reads_P_cv hpriv_none_P hr_e0
    have hnoPriv_tailB : OpenTerm.NoPriv tail_b := (noPriv_of_bindRaw_cv hnoPriv_tb).2
    have hnoPriv_tailBc : OpenTerm.NoPriv tail_b_c :=
      noPriv_of_lvlMapEq_cv (openTermH_lvlMapEq_symm htail_b_lvl) hnoPriv_tailB
    have hsj_eq : s_j = tail_b_c :=
      PartialRepl.eq_of_no_priv hpr_j (noPriv_mentions_privList_cv hnoPriv_tailBc)
    subst hsj_eq
    have hlen_s1 : bs_s1.length = bs_b.length := hm.length_eq
    have hlen_s0 : bs_s0.length = bs_b.length + bs_s2.length := by
      rw [hssp, List.length_append, hlen_s1]
    have hcast_eq : bev.fe.np + f.val + bs_s0.length = bev.fe.np + f.val + bs_b.length + bs_s2.length := by
      omega
    obtain ⟨Δ_s1, Δ_s2, hΔs_split⟩ := ctx_split_cv (Δ_s0.castEnd hcast_eq)
    have hΓ_s_split : (defAuxEnv P b syn bev)[Γ_def ++ Δ_s1 ++ Δ_s2] ⊢ ok := by
      rw [Tele.append_assoc, ← hΔs_split]
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁),
          (defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ ok →
          (defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd h] ⊢ ok := by
        intro _ _ h _ hwf; subst h; exact hwf
      exact hgo hcast_eq Δ_s0 hΓ_s0
    have hΓ_s1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_s1] ⊢ ok := by
      have h := ctx_wf_take_cv hΓ_s_split 0 (Nat.zero_le _)
      simpa [Ctx.take_zero] using h
    have hbs_s1_cl : ∀ p ∈ bs_s1, p.2.ClosedAt 0 := fun p hp =>
      hbs_s0_cl p (hssp ▸ List.mem_append_left _ hp)
    have hdoms_s1 : ∀ k : Fin bs_s1.length,
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ_def ++ Δ_s1.take k.val (Nat.le_of_lt (by omega))))
          (localMapT (ordIds ++ (bs_s1.take k.val).map Prod.fst) (bev.fe.np + f.val + k.val))
          (OpenTerm.close bev.priv (bs_s1[k]).2) (Δ_s1.proj (k.cast hlen_s1)) := by
      intro k
      have hk_s : k.val < bs_s0.length := by omega
      have hrk := hdoms_s0 ⟨k.val, hk_s⟩
      have htake_bs : bs_s0.take k.val = bs_s1.take k.val := by
        rw [hssp, List.take_append_of_le_length (by omega)]
      have hget_bs : bs_s0[k.val]'hk_s = bs_s1[k] := by
        simp only [hssp, Fin.getElem_fin, List.getElem_append_left k.isLt]
      have htake_Δ : Δ_s0.take k.val (Nat.le_of_lt hk_s) = Δ_s1.take k.val (by omega) := by
        have h1 := ctx_castEnd_take_eq_cv hlen_s0 Δ_s0 k.val (by omega)
        have h2 : (Δ_s0.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_s0) :
            Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
              (bev.fe.np + f.val + (bs_b.length + bs_s2.length))) =
            (Δ_s1 ++ Δ_s2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_b.length bs_s2.length) := by
          rw [← hΔs_split, tele_castEnd_trans_cv]
        rw [h2, ctx_take_append_left_cv Δ_s1 Δ_s2 k.val (by omega) (by omega)] at h1
        exact h1.symm
      have hproj_Δ : Δ_s0.proj ⟨k.val, hk_s⟩ = Δ_s1.proj (k.cast hlen_s1) := by
        have h1 := ctx_castEnd_proj_eq_cv hlen_s0 Δ_s0 ⟨k.val, by omega⟩
        have h2 : (Δ_s0.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_s0) :
            Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
              (bev.fe.np + f.val + (bs_b.length + bs_s2.length))) =
            (Δ_s1 ++ Δ_s2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_b.length bs_s2.length) := by
          rw [← hΔs_split, tele_castEnd_trans_cv]
        rw [h2] at h1
        exact h1.symm.trans (ctx_proj_append_left_cv Δ_s1 Δ_s2 (k.cast hlen_s1))
      simp only [Fin.getElem_fin] at hrk
      rw [htake_bs, hget_bs, htake_Δ, hproj_Δ] at hrk
      exact hrk
    have heq_s1 : CtxEquiv (defAuxEnv P b syn bev) (Γ_def ++ Δ_s1) (Γ_def ++ Δ_b) := by
      have hcast_eq_s1 : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂)
          (Δa : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) (bev.fe.np + f.val + d₁))
          (Δb : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) (bev.fe.np + f.val + d₁)),
          CtxEquiv (defAuxEnv P b syn bev) (Γ_def ++ Δa.castEnd (congrArg (bev.fe.np + f.val + ·) hd))
            (Γ_def ++ Δb.castEnd (congrArg (bev.fe.np + f.val + ·) hd)) →
          CtxEquiv (defAuxEnv P b syn bev) (Γ_def ++ Δa) (Γ_def ++ Δb) := by
        intro d₁ d₂ hd Δa Δb h; subst hd; exact h
      refine hcast_eq_s1 hlen_s1.symm Δ_s1 Δ_b ?_
      exact matchedBinders_defAux_equiv hlay bev hgK (Nat.le_add_right _ _) hΓ_def_wf hparam_def
        hordIds_len hP_ordIds hm hbs_s1_cl hbs_b_cl hnd_ord_bsb
        (by have hgo : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) (bev.fe.np + f.val + d₁)),
              ((defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ ok) →
              ((defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd (congrArg (bev.fe.np + f.val + ·) hd)] ⊢ ok) := by
              intro _ _ hd _ h; subst hd; exact h
            exact hgo hlen_s1.symm Δ_s1 hΓ_s1)
        (by have hgo : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) (bev.fe.np + f.val + d₁)),
              ((defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ ok) →
              ((defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd (congrArg (bev.fe.np + f.val + ·) hd)] ⊢ ok) := by
              intro _ _ hd _ h; subst hd; exact h
            exact hgo hlen_s1.symm Δ_b hΓ_b)
        (fun k => by
          rw [ctx_castEnd_take_eq_cv hlen_s1.symm, ctx_castEnd_proj_eq_cv hlen_s1.symm]
          exact hdoms_s1 k)
        (fun k => by
          rw [ctx_castEnd_take_eq_cv hlen_s1.symm, ctx_castEnd_proj_eq_cv hlen_s1.symm]
          exact hdoms_b k)
    -- Run `canonWalk_reads_bindRaw` on `hcw_s2 : CanonWalk P.rows uK bK_g tail_b_c bs_s2 tail_s0` in `Γ_def ++ Δ_b`
    have hfst_s1_b : bs_s1.map Prod.fst = bs_b.map Prod.fst := by
      apply List.ext_getElem (by simp [hm.length_eq])
      intro i h1 h2; simp only [List.getElem_map]
      exact ((List.forall₂_iff_get.mp hm).2 i (by simpa using h1) (by simpa using h2)).1
    have hnd_b_s2 : ((ordIds ++ bs_b.map Prod.fst) ++ bs_s2.map Prod.fst).Nodup := by
      rw [← hfst_s1_b]
      simpa only [ordIds, hssp, List.map_append, List.append_assoc] using hnd_ord_bs0
    have hlen_ord_b : (ordIds ++ bs_b.map Prod.fst).length = bev.fe.np + f.val + bs_b.length := by
      simp only [List.length_append, List.length_map, hordIds_len]
    obtain ⟨_, _, Δ_s2', e_tail_s0', u_s0', hΓ_s2', hty_s0', hdoms_s2', hrtail_s0', _, hdeq_walk⟩ :=
      canonWalk_reads_bindRaw hE_def hdefs_def hgK bev.universes_nodup hcw_s2
        hlen_ord_b hnd_b_s2 hΓ_b htail_bc_cl hrtail_bc hty_bc
    -- Compare `(Δ_s2, e_tail_s0_cast)` (over `Γ_def ++ Δ_s1`) against `(Δ_s2', e_tail_s0')` (over `Γ_def ++ Δ_b`)
    let e_tail_s0_cast := e_tail_s0.rename (Fin.cast hcast_eq)
    have hty_s0_cast : (defAuxEnv P b syn bev)[(Γ_def ++ Δ_s1) ++ Δ_s2] ⊢ e_tail_s0_cast : .sort u_tail := by
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
          (x : Expr (defAuxSigs P b syn) syn.universes.length m₁),
          ((defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ x : .sort u_tail) →
          ((defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd h] ⊢ x.rename (Fin.cast h) : .sort u_tail) := by
        intro m₁ _ h _ _ ht; subst h
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id]; exact ht
      have h1 := hgo hcast_eq Δ_s0 e_tail_s0 hty_s0
      rwa [hΔs_split, ← Tele.append_assoc] at h1
    have hrtail_s0_cast : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup (.ofCtx ((Γ_def ++ Δ_s1) ++ Δ_s2))
        (localMapT ((ordIds ++ bs_b.map Prod.fst) ++ bs_s2.map Prod.fst)
          (bev.fe.np + f.val + bs_b.length + bs_s2.length))
        (OpenTerm.close bev.priv tail_s0) e_tail_s0_cast := by
      have hxs_eq : ordIds ++ bs_s0.map Prod.fst = (ordIds ++ bs_b.map Prod.fst) ++ bs_s2.map Prod.fst := by
        simp only [ordIds, hssp, List.map_append, hfst_s1_b, List.append_assoc]
      have hrt0 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ_def ++ Δ_s0))
          (localMapT ((ordIds ++ bs_b.map Prod.fst) ++ bs_s2.map Prod.fst) (bev.fe.np + f.val + bs_s0.length))
          (OpenTerm.close bev.priv tail_s0) e_tail_s0 := by
        rw [← hxs_eq]; exact hrtail_s0
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
          (x : Expr (defAuxSigs P b syn) syn.universes.length m₁) (xs : List Nat),
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ)) (localMapT xs m₁) (OpenTerm.close bev.priv tail_s0) x →
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ.castEnd h)) (localMapT xs m₂) (OpenTerm.close bev.priv tail_s0) (x.rename (Fin.cast h)) := by
        intro m₁ _ h _ _ _ hr; subst h
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id]; exact hr
      have h1 := hgo hcast_eq Δ_s0 e_tail_s0 ((ordIds ++ bs_b.map Prod.fst) ++ bs_s2.map Prod.fst) hrt0
      rwa [hΔs_split, ← Tele.append_assoc] at h1
    have hdoms_s2 : ∀ k : Fin bs_s2.length,
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx ((Γ_def ++ Δ_s1) ++ Δ_s2.take k.val (Nat.le_of_lt k.isLt)))
          (localMapT ((ordIds ++ bs_b.map Prod.fst) ++ (bs_s2.take k.val).map Prod.fst)
            (bev.fe.np + f.val + bs_b.length + k.val))
          (OpenTerm.close bev.priv (bs_s2[k]).2) (Δ_s2.proj k) := by
      intro k
      have hk_s : bs_b.length + k.val < bs_s0.length := by omega
      have hrk := hdoms_s0 ⟨bs_b.length + k.val, hk_s⟩
      simp only [Fin.getElem_fin] at hrk
      have hget_bs : bs_s0[bs_b.length + k.val]'hk_s = bs_s2[k] := by
        simp only [hssp, List.getElem_append_right (by omega : bs_s1.length ≤ bs_b.length + k.val),
          hlen_s1, Nat.add_sub_cancel_left]; rfl
      have htake_bs : bs_s0.take (bs_b.length + k.val) = bs_s1 ++ bs_s2.take k.val := by
        rw [hssp, List.take_append, hlen_s1, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      have hassoc : bev.fe.np + f.val + (bs_b.length + k.val) = bev.fe.np + f.val + bs_b.length + k.val :=
        (Nat.add_assoc _ _ _).symm
      rw [hget_bs, htake_bs, List.map_append, hfst_s1_b, ← List.append_assoc] at hrk
      have htr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂)
          (ΔL : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
          (ΔR : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₂)
          (x : Expr (defAuxSigs P b syn) syn.universes.length m₁)
          (y : Expr (defAuxSigs P b syn) syn.universes.length m₂)
          (hΔ : ΔL.castEnd h = ΔR) (hx : x.rename (Fin.cast h) = y),
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ ΔL)) (localMapT ((ordIds ++ bs_b.map Prod.fst) ++ (bs_s2.take k.val).map Prod.fst) m₁)
            (OpenTerm.close bev.priv (bs_s2[k]).2) x →
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ ΔR)) (localMapT ((ordIds ++ bs_b.map Prod.fst) ++ (bs_s2.take k.val).map Prod.fst) m₂)
            (OpenTerm.close bev.priv (bs_s2[k]).2) y := by
        intro m₁ _ h _ _ _ _ hΔ hx hr; subst h; subst hΔ
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id] at hx; subst hx; exact hr
      have hcast_back : (Δ_s0.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_s0) :
          Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
            (bev.fe.np + f.val + (bs_b.length + bs_s2.length))) =
          (Δ_s1 ++ Δ_s2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_b.length bs_s2.length) := by
        rw [← hΔs_split, tele_castEnd_trans_cv]
      have hrk' := htr hassoc (Δ_s0.take (bs_b.length + k.val) (Nat.le_of_lt hk_s))
        (Δ_s1 ++ Δ_s2.take k.val (Nat.le_of_lt k.isLt))
        (Δ_s0.proj ⟨bs_b.length + k.val, hk_s⟩) (Δ_s2.proj k)
        (by
          have h1 := ctx_castEnd_take_eq_cv hlen_s0 Δ_s0 (bs_b.length + k.val) (by omega)
          rw [hcast_back] at h1
          rw [← h1]
          exact ctx_take_append_right_cv Δ_s1 Δ_s2 k.val (Nat.le_of_lt k.isLt))
        (by
          have h1 := ctx_castEnd_proj_eq_cv hlen_s0 Δ_s0 ⟨bs_b.length + k.val, by omega⟩
          rw [hcast_back] at h1
          have h2 := ctx_proj_append_right_cv Δ_s1 Δ_s2 k
          exact (congrArg (Expr.rename (Fin.cast hassoc)) h1.symm).trans h2)
        hrk
      rwa [← Tele.append_assoc] at hrk'
    have ⟨_, _, hpi_s2_eq⟩ := reads_same_tele_defeq_cv hE_def bev.universes_nodup
      heq_s1 hΓ_s_split hΓ_s2' hty_s0_cast hty_s0'
      hdoms_s2 hdoms_s2' hrtail_s0_cast hrtail_s0'
    -- `Ctx.pi e_tail_s0_cast Δ_s2 ≡ Ctx.pi e_tail_s0' Δ_s2' ≡ e_tail_bc typ` in `Γ_def ++ Δ_s1`
    have htail_conv_s1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_s1] ⊢
        Ctx.pi e_tail_s0_cast Δ_s2 ≡ e_tail_bc typ :=
      hpi_s2_eq.trans (typeEq_map_ctx (ctxEquiv_toRight (ctxEquiv_symm heq_s1)) (.single ⟨u_bc, hdeq_walk.symm⟩))
    have hpi_s0_to_b : (defAuxEnv P b syn bev)[Γ_def] ⊢
        Ctx.pi (Ctx.pi e_tail_s0_cast Δ_s2) Δ_s1 ≡ Ctx.pi e_tail_bc Δ_b typ :=
      ctx_pi_typeEq_ctxEquiv_cv hΓ_s1 hΓ_b heq_s1 htail_conv_s1
    have hpi_reassoc : Ctx.pi (Ctx.pi e_tail_s0_cast Δ_s2) Δ_s1 = Ctx.pi e_tail_s0 Δ_s0 := by
      rw [← ctx_pi_append_cv, ← hΔs_split, ctx_castEnd_pi_cv]
    rw [hpi_reassoc, ← hpi_b_eq] at hpi_s0_to_b
    exact hpi_conv.trans hpi_s0_to_b

/-- Joint induction proving `ordCtx_ren_wf` at every `k ≤ nOrd` (`ctor-valid.md` §§1, 2.2). -/
theorem ordCtx_ren_wf {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c k hk] ⊢
      (fun v => .var (ordToDefAuxRen hlay bev hprov a c k hk v)) ⊣
      (ordCtx P (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
        (ordCut bev a c k hk) (ordCut_le_nf bev a c k hk)).map
        (baseToDefAux P b syn bev).sigs := by
  let j := Fin.natAdd b.types.length a
  let c_aux := c.cast (bev.dims_aux_ctors a)
  let ev := bev.ctor j c_aux
  induction k with
  | zero =>
    have hcut0 : (ev.ordBefore (ordCut bev a c 0 hk)).length = 0 := by
      have h1 := congrArg List.length (ordBefore_ordCut hlay bev hprov a c 0 hk)
      simp only [List.length_map, nonChildBefore, List.finRange_zero, List.filter_nil, List.length_nil] at h1
      exact h1
    have hordCtx0 : ordCtx P ev (ordCut bev a c 0 hk) (ordCut_le_nf bev a c 0 hk) =
        bev.fe.params.castEnd (by omega) := by
      have h := ordCtx_const_of_len_eq_cv P ev (Nat.zero_le _) (Nat.zero_le _)
        (ordCut_le_nf bev a c 0 hk) (by rw [hcut0]; simp [CtorEv.ordBefore_zero])
      rw [h]; unfold ordCtx; exact tele_castEnd_trans_cv _ _ bev.fe.params
    have hparam := defAux_paramWF_ordCtx (bev := bev) a c 0 hk (m := 0) (Δ := .nil) (defAuxOrdCtx_wf (bev := bev) a c 0 hk)
    have hmap_cast : ∀ {m : Nat} (hm : bev.fe.np = m) (r : Ren m (bev.fe.np + 0))
        (hr : ∀ w : Var m, (r w).val = w.val) (v : Var m),
        (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c 0 hk] ⊢
          .var (r v) :
          (Ctx.get v (Ctx.map (baseToDefAux P b syn bev).sigs (bev.fe.params.castEnd hm))).subst
            (fun w => .var (r w)) := by
      intro m hm r hr v
      subst hm
      have hparamEq : (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs =
          bev.fe.params.map (baseToDefAux P b syn bev).sigs := by
        have hpre : (baseToDefAux P b syn bev).sigs =
            (famAxPrefix P.ζ syn.universes.length b.types.length) ≫ (pubToDefAux P b syn bev).sigs :=
          sigsPrefix_eq _ _
        have hgo : ∀ {n : Nat} (Γ : Ctx P.ζ syn.universes.length 0 n),
            (Γ.map (famAxPrefix P.ζ syn.universes.length b.types.length)).map (pubToDefAux P b syn bev).sigs =
              Γ.map (baseToDefAux P b syn bev).sigs := by
          intro n Γ; induction Γ with
          | nil => rfl
          | snoc Γ' A ih =>
            change (Ctx.map (pubToDefAux P b syn bev).sigs (Ctx.map (famAxPrefix P.ζ syn.universes.length b.types.length) Γ')).snoc
                ((A.map (famAxPrefix P.ζ syn.universes.length b.types.length)).map (pubToDefAux P b syn bev).sigs) =
              (Ctx.map (baseToDefAux P b syn bev).sigs Γ').snoc (A.map (baseToDefAux P b syn bev).sigs)
            rw [ih, hpre]
            exact congrArg _ ((Expr.functor syn.universes.length _).map_comp_apply _ _ A).symm
        exact hgo bev.fe.params
      have hren_id : ∀ w : Fin bev.fe.np, r w = ⟨w.val, by omega⟩ := fun w => Fin.ext (hr w)
      have hv := hparam v
      rw [hparamEq] at hv
      have hsub_eq : (fun w : Fin bev.fe.np => (.var (r w) : Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + 0))) =
          (fun w : Fin bev.fe.np => .var ⟨w.val, by omega⟩) := by
        funext w; rw [hren_id w]
      rw [hsub_eq, hren_id v]
      exact hv
    intro v
    rw [hordCtx0]
    exact hmap_cast (by change bev.fe.np = bev.fe.np + (ev.ordBefore (ordCut bev a c 0 hk)).length; omega)
      (ordToDefAuxRen hlay bev hprov a c 0 hk)
      (fun w => by
        unfold ordToDefAuxRen
        have hwlt : w.val < bev.fe.np := by
          have := w.isLt; change w.val < bev.fe.np + (ev.ordBefore (ordCut bev a c 0 hk)).length at this; omega
        simp [hwlt]) v
  | succ k' ih =>
    have hk' : k' < ((bev.entry a).J.ctors (bev.entry a).sort c).nfields := hk
    have hih := ih (Nat.le_of_lt hk')
    let f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields := ⟨k', hk'⟩
    let g := wr bev a c f
    let g_ev := evPos bev a c f
    have hcut_k' : ordCut bev a c k' (Nat.le_of_lt hk') = g_ev.val := by
      unfold ordCut; rw [dite_eq_left hk']; rfl
    have hcut_lt : ordCut bev a c k' (Nat.le_of_lt hk') < ordCut bev a c (k' + 1) hk :=
      ordCut_lt_succ_cv bev hprov a c k' hk'
    have hΓ_k'_wf : (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c k' (Nat.le_of_lt hk')] ⊢ ok :=
      defAuxOrdCtx_wf (bev := bev) a c k' (Nat.le_of_lt hk')
    have hsnoc_def := defAuxOrdCtx_snoc bev a c f
    cases his : auxIsChild P b syn bev a c f with
    | true =>
      -- Child field: `ordCtx` does not grow; weaken `hih` by 1 binder into `defAuxOrdCtx (k' + 1)`!
      have hlen_eq : (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length =
          (ev.ordBefore (ordCut bev a c (k' + 1) hk)).length := by
        have h1 := congrArg List.length (ordBefore_ordCut hlay bev hprov a c k' (Nat.le_of_lt hk'))
        have h2 := congrArg List.length (ordBefore_ordCut hlay bev hprov a c (k' + 1) hk)
        have hnc := nonChildBefore_succ_cv bev a c k' hk'
        rw [his] at hnc
        simp only [Bool.true_eq_false, ↓reduceIte, List.append_nil, List.length_map] at h1 h2 hnc
        rw [h1, h2, hnc, List.length_map]
      have hord_eq : ordCtx P ev (ordCut bev a c (k' + 1) hk) (ordCut_le_nf bev a c (k' + 1) hk) =
          (ordCtx P ev (ordCut bev a c k' (Nat.le_of_lt hk')) (ordCut_le_nf bev a c k' (Nat.le_of_lt hk'))).castEnd
            (congrArg (bev.fe.np + ·) hlen_eq) :=
        ordCtx_const_of_len_eq_cv P ev (Nat.le_of_lt hcut_lt)
          (ordCut_le_nf bev a c k' (Nat.le_of_lt hk')) (ordCut_le_nf bev a c (k' + 1) hk) hlen_eq
      -- Weakened `hih` in `defAuxOrdCtx (k' + 1)`
      let ty_f_c :=
        ((((((P.E.get (bev.entry a).η).block.ctors (bev.entry a).sort c).ordinary f).type.map
          (famAxPrefix P.ζ syn.universes.length b.types.length)){(bev.entry a).us}).subst
            (Subst.liftN (bev.entry a).d f.val)).map (pubToDefAux P b syn bev).sigs
      have hwk := SubstWF.comp hih (SubstWF.wk ty_f_c hΓ_k'_wf)
      rw [← hsnoc_def] at hwk
      -- Pointwise equality of `ordToDefAuxRen (k' + 1)` with `Subst.comp (ordToDefAuxRen k') Subst.wk`
      have hcast_ren : ∀ (m : Nat) (hm : bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length = m)
          (v : Var m),
          ordToDefAuxRen hlay bev hprov a c (k' + 1) hk (v.cast (hm.symm.trans (congrArg (bev.fe.np + ·) hlen_eq))) =
            (ordToDefAuxRen hlay bev hprov a c k' (Nat.le_of_lt hk') (v.cast hm.symm)).castSucc := by
        intro m hm v
        unfold ordToDefAuxRen
        by_cases hv : v.val < bev.fe.np
        · simp only [Fin.val_cast, hv, ↓reduceDIte, Fin.castSucc]; rfl
        · simp only [Fin.val_cast, hv, ↓reduceDIte]
          have hnc := nonChildBefore_succ_cv bev a c k' hk'
          rw [his] at hnc
          simp only [Bool.true_eq_false, ↓reduceIte, List.append_nil] at hnc
          apply Fin.ext
          simp only [Fin.val_castSucc, hnc, List.getElem_map, Fin.val_castSucc]
      -- Transport `hwk` across `hord_eq`
      have htr : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (Γ₁ : Ctx (defAuxSigs P b syn) syn.universes.length 0 m₁)
          (σ₁ : Subst (defAuxSigs P b syn) syn.universes.length m₁ (bev.fe.np + (k' + 1)))
          (σ₂ : Subst (defAuxSigs P b syn) syn.universes.length m₂ (bev.fe.np + (k' + 1))),
          ((defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c (k' + 1) hk] ⊢ σ₁ ⊣ Γ₁) →
          (∀ v : Var m₂, σ₂ v = σ₁ (v.cast hm.symm)) →
          ((defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c (k' + 1) hk] ⊢ σ₂ ⊣ Γ₁.castEnd hm) := by
        intro m₁ m₂ hm Γ₁ σ₁ σ₂ hσ hpt; subst hm
        have hσeq : σ₂ = σ₁ := funext fun v => hpt v
        rw [hσeq]; exact hσ
      have hmap_castEnd : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Γ : Ctx P.ζ syn.universes.length 0 m₁),
          Ctx.map (baseToDefAux P b syn bev).sigs (Γ.castEnd hm) =
            (Ctx.map (baseToDefAux P b syn bev).sigs Γ).castEnd hm := by
        intro _ _ hm _; subst hm; rfl
      rw [hord_eq, hmap_castEnd]
      refine htr (congrArg (bev.fe.np + ·) hlen_eq) _ _ _ hwk fun v => ?_
      have h1 := hcast_ren _ (congrArg (bev.fe.np + ·) hlen_eq) v
      have hv_cast : v.cast ((congrArg (bev.fe.np + ·) hlen_eq).symm.trans (congrArg (bev.fe.np + ·) hlen_eq)) = v :=
        Fin.ext rfl
      rw [hv_cast] at h1
      simpa only [Subst.comp, Subst.wk, Expr.subst] using congrArg Expr.var h1
    | false =>
      -- Non-child ordinary field: `ev.exit g_ev = .ordinary O hO_conv`, use `aux_ord_nonChild_step_cv`!
      have hsynOrd : syn.exits j c_aux g = .ordinary := by
        unfold auxIsChild at his
        cases hx : syn.exits j c_aux g with
        | ordinary => rfl
        | recursive _ _ => rw [hx] at his; simp at his
      have hO : ∃ O hO, ev.exit g_ev = .ordinary O hO := by
        have hE := bev.reads.2.2.1 j c_aux g
        dsimp only at hE
        rw [hsynOrd] at hE
        cases hx : (bev.ctor j c_aux).exit ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ with
        | ordinary O hO_c => exact ⟨O, hO_c, hx⟩
        | recursive _ _ _ _ _ _ => rw [hx] at hE; exact hE.elim
      let O := hO.choose
      have hO_ex : ev.exit g_ev = .ordinary O hO.choose_spec.choose := hO.choose_spec.choose_spec
      let e₀ := collapseExpr P ev g_ev.val g_ev.isLt.le O
      let e₀_cut := e₀.rename
        (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c f).symm))
      have hconv_f := aux_ord_nonChild_step_cv hlay bev hprov a c f his hih hO
      -- `ordCtx (ordCut (k' + 1))` is `((ordCtx (ordCut k')).snoc e₀_cut).castEnd ...`
      have hlen_succ : (ev.ordBefore (ordCut bev a c (k' + 1) hk)).length =
          (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length + 1 := by
        have h1 := congrArg List.length (ordBefore_ordCut hlay bev hprov a c k' (Nat.le_of_lt hk'))
        have h2 := congrArg List.length (ordBefore_ordCut hlay bev hprov a c (k' + 1) hk)
        have hnc := nonChildBefore_succ_cv bev a c k' hk'
        rw [his] at hnc
        simp only [List.length_map] at h1 h2
        simp only [↓reduceIte] at hnc
        rw [h1, h2, hnc, List.length_append, List.length_map, List.length_singleton]
      have hlen_g1_step : (ev.ordBefore (g_ev.val + 1)).length = (ev.ordBefore g_ev.val).length + 1 := by
        have hs := ev.ordBefore_succ g_ev
        change (ev.ordBefore (g_ev.val + 1)).length =
          (ev.ordBefore g_ev.val).length + if ev.isRec g_ev then 0 else 1 at hs
        have hnr : ev.isRec g_ev = false := by simp [CtorEv.isRec, hO_ex]
        rw [hnr] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        exact hs
      have hlen_g1 : (ev.ordBefore (g_ev.val + 1)).length =
          (ev.ordBefore (ordCut bev a c (k' + 1) hk)).length := by
        rw [hlen_g1_step, ← hcut_k', hlen_succ]
      have hord_g1 : ordCtx P ev (ordCut bev a c (k' + 1) hk) (ordCut_le_nf bev a c (k' + 1) hk) =
          (ordCtx P ev (g_ev.val + 1) g_ev.isLt).castEnd (congrArg (bev.fe.np + ·) hlen_g1) :=
        ordCtx_const_of_len_eq_cv P ev (by omega) g_ev.isLt (ordCut_le_nf bev a c (k' + 1) hk) hlen_g1
      have hord_snoc : ordCtx P ev (g_ev.val + 1) g_ev.isLt =
          ((ordCtx P ev (ordCut bev a c k' (Nat.le_of_lt hk')) (ordCut_le_nf bev a c k' (Nat.le_of_lt hk'))).snoc
            e₀_cut).castEnd (by rw [hcut_k', hlen_g1_step, Nat.add_assoc]) := by
        conv_lhs => unfold ordCtx
        dsimp only
        split
        · next O' hO' hEx =>
          have heqO : O' = O := by rw [hO_ex] at hEx; cases hEx; rfl
          subst heqO
          have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ ≤ ev.nf) (h2 : m₂ ≤ ev.nf)
              (hstep : (ev.ordBefore (m₁ + 1)).length = (ev.ordBefore m₁).length + 1)
              (x : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length)),
              ((ordCtx P ev m₁ h1).snoc x).castEnd
                  (show bev.fe.np + (ev.ordBefore m₁).length + 1 = bev.fe.np + (ev.ordBefore (m₁ + 1)).length by
                    rw [hstep, Nat.add_assoc]) =
                ((ordCtx P ev m₂ h2).snoc
                  (x.rename (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)))).castEnd
                  (show bev.fe.np + (ev.ordBefore m₂).length + 1 = bev.fe.np + (ev.ordBefore (m₁ + 1)).length by
                    rw [← hm, hstep, Nat.add_assoc]) := by
            intro m₁ m₂ hm h1 h2 hstep x; subst hm
            have hid : (Fin.cast (rfl : bev.fe.np + (ev.ordBefore m₁).length = bev.fe.np + (ev.ordBefore m₁).length) :
                Ren (bev.fe.np + (ev.ordBefore m₁).length) (bev.fe.np + (ev.ordBefore m₁).length)) = Ren.id := rfl
            rw [hid, Expr.rename_id]
          exact hgo (ordCut_eq_evPos_cv bev a c f).symm g_ev.isLt.le
            (ordCut_le_nf bev a c k' (Nat.le_of_lt hk')) hlen_g1_step e₀
        · next _ _ _ _ _ _ hEx => rw [hO_ex] at hEx; cases hEx
      -- Combine `hord_g1` + `hord_snoc`
      have hord_eq : ordCtx P ev (ordCut bev a c (k' + 1) hk) (ordCut_le_nf bev a c (k' + 1) hk) =
          ((ordCtx P ev (ordCut bev a c k' (Nat.le_of_lt hk')) (ordCut_le_nf bev a c k' (Nat.le_of_lt hk'))).snoc
            e₀_cut).castEnd (by rw [hlen_succ, Nat.add_assoc]) := by
        rw [hord_g1, hord_snoc, tele_castEnd_trans_cv]
      -- Build `SubstWF` into `((ordCtx k').snoc ...).map baseToDefAux` using `SubstWF.wk` + `hconv_f`
      let Γ_k' := defAuxOrdCtx P b syn bev a c k' (Nat.le_of_lt hk')
      let ty_f :=
        ((((((P.E.get (bev.entry a).η).block.ctors (bev.entry a).sort c).ordinary f).type.map
          (famAxPrefix P.ζ syn.universes.length b.types.length)){(bev.entry a).us}).subst
            (Subst.liftN (bev.entry a).d f.val)).map (pubToDefAux P b syn bev).sigs
      let σ_prev : Subst (defAuxSigs P b syn) syn.universes.length
          (bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length)
          (bev.fe.np + k' + 1) :=
        fun v => .var (ordToDefAuxRen hlay bev hprov a c k' (Nat.le_of_lt hk') v).castSucc
      have hσ_prev : (defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢ σ_prev ⊣
          (ordCtx P ev (ordCut bev a c k' (Nat.le_of_lt hk'))
            (ordCut_le_nf bev a c k' (Nat.le_of_lt hk'))).map (baseToDefAux P b syn bev).sigs := by
        have hwk := SubstWF.comp hih (SubstWF.wk ty_f hΓ_k'_wf)
        exact hwk
      let σ_snoc : Subst (defAuxSigs P b syn) syn.universes.length
          (bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length + 1)
          (bev.fe.np + k' + 1) :=
        Fin.lastCases (.var (Fin.last (bev.fe.np + k'))) σ_prev
      have hσ_snoc : (defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢ σ_snoc ⊣
          ((ordCtx P ev (ordCut bev a c k' (Nat.le_of_lt hk'))
            (ordCut_le_nf bev a c k' (Nat.le_of_lt hk'))).snoc e₀_cut).map (baseToDefAux P b syn bev).sigs := by
        have hwk_snoc : ∀ (x : Expr (defAuxSigs P b syn) syn.universes.length
            (bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length)),
            x.wk.subst σ_snoc = x.subst σ_prev := by
          intro x
          rw [Expr.wk, Expr.wkFrom, Expr.rename_subst]
          congr 1; funext w
          have hwk_eq : Ren.wkFrom (bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length) w = w.castSucc :=
            Fin.ext (by simp [Ren.wkFrom, w.isLt])
          dsimp only [Subst.precomp]
          rw [hwk_eq]
          exact Fin.lastCases_castSucc w
        have hget_last : ∀ {n : Nat} (Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n)
            (A : Expr (defAuxSigs P b syn) syn.universes.length n),
            Ctx.get (Fin.last n) (Γ.snoc A) = A.wk := by
          intro n Γ A; simp [Ctx.get]
        intro v
        refine Fin.lastCases ?_ ?_ v
        · -- `v = Fin.last _`: target is `(.var (Fin.last _)) : (e₀_cut.map baseToDefAux).subst σ_prev`
          change (defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢
            σ_snoc (Fin.last _) :
            (Ctx.get (Fin.last _) (((ordCtx P ev (ordCut bev a c k' (Nat.le_of_lt hk'))
              (ordCut_le_nf bev a c k' (Nat.le_of_lt hk'))).map (baseToDefAux P b syn bev).sigs).snoc
              (e₀_cut.map (baseToDefAux P b syn bev).sigs))).subst σ_snoc
          rw [hget_last, hwk_snoc]
          simp only [σ_snoc, Fin.lastCases_last]
          have hΓ_next_wf : (defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢ ok := by
            rw [← hsnoc_def]; exact defAuxOrdCtx_wf (bev := bev) a c (k' + 1) hk
          have hvar : (defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢
              .var (Fin.last (bev.fe.np + k')) : ty_f.wk := by
            simpa only [hget_last] using hΓ_next_wf.var (Fin.last (bev.fe.np + k'))
          have hsub_eq : (e₀_cut.map (baseToDefAux P b syn bev).sigs).subst σ_prev =
              ((e₀_cut.rename (ordToDefAuxRen hlay bev hprov a c k' (Nat.le_of_lt hk'))).map
                (baseToDefAux P b syn bev).sigs).wk := by
            have hsr : ∀ {n₁ n₂ : Nat} (r : Ren n₁ n₂) (x : Expr (defAuxSigs P b syn) syn.universes.length n₁),
                x.subst (fun w => .var (r w)) = x.rename r := by
              intro n₁ n₂ r x
              have h1 := Expr.rename_subst (Subst.id (ζ := defAuxSigs P b syn) (ℓ := syn.universes.length) (n := n₂)) r x
              rw [Expr.subst_id] at h1
              exact h1.symm
            change (e₀_cut.map (baseToDefAux P b syn bev).sigs).subst
              (fun w => .var (ordToDefAuxRen hlay bev hprov a c k' (Nat.le_of_lt hk') w).castSucc) = _
            rw [hsr (fun w => (ordToDefAuxRen hlay bev hprov a c k' (Nat.le_of_lt hk') w).castSucc),
              ← Expr.map_rename]
            conv_rhs => rw [Expr.wk, Expr.wkFrom, ← Expr.map_rename, Expr.rename_rename]
            exact congrArg (Expr.map (baseToDefAux P b syn bev).sigs)
              (congrArg (fun r => Expr.rename r e₀_cut)
                (funext fun w => Fin.ext (by simp [Ren.comp, Ren.wkFrom])))
          rw [hsub_eq]
          have hconv_wk : (defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢
              ty_f.wk ≡ ((e₀_cut.rename (ordToDefAuxRen hlay bev hprov a c k' (Nat.le_of_lt hk'))).map
                (baseToDefAux P b syn bev).sigs).wk typ := by
            have h := TypeEq.substitution (SubstWF.wk ty_f hΓ_k'_wf) hconv_f
            simpa only [Expr.subst_wk] using h
          exact hconv_wk.conv hvar
        · -- `v = w.castSucc`: reduces to `hσ_prev w`
          intro w
          change (defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢
            σ_snoc w.castSucc :
            (Ctx.get w.castSucc (((ordCtx P ev (ordCut bev a c k' (Nat.le_of_lt hk'))
              (ordCut_le_nf bev a c k' (Nat.le_of_lt hk'))).map (baseToDefAux P b syn bev).sigs).snoc
              (e₀_cut.map (baseToDefAux P b syn bev).sigs))).subst σ_snoc
          rw [Ctx.get_castSucc, hwk_snoc]
          simp only [σ_snoc, Fin.lastCases_castSucc]
          exact hσ_prev w
      have hmap_castEnd : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Γ : Ctx P.ζ syn.universes.length 0 m₁),
          Ctx.map (baseToDefAux P b syn bev).sigs (Γ.castEnd hm) =
            (Ctx.map (baseToDefAux P b syn bev).sigs Γ).castEnd hm := by
        intro _ _ hm _; subst hm; rfl
      rw [hsnoc_def, hord_eq, hmap_castEnd]
      -- Transport `hσ_snoc` across `castEnd` and check pointwise equality with `ordToDefAuxRen (k' + 1)`
      have htr : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (Γ₁ : Ctx (defAuxSigs P b syn) syn.universes.length 0 m₁)
          (σ₁ : Subst (defAuxSigs P b syn) syn.universes.length m₁ (bev.fe.np + k' + 1))
          (σ₂ : Subst (defAuxSigs P b syn) syn.universes.length m₂ (bev.fe.np + k' + 1)),
          ((defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢ σ₁ ⊣ Γ₁) →
          (∀ v : Var m₂, σ₂ v = σ₁ (v.cast hm.symm)) →
          ((defAuxEnv P b syn bev)[Γ_k'.snoc ty_f] ⊢ σ₂ ⊣ Γ₁.castEnd hm) := by
        intro m₁ m₂ hm Γ₁ σ₁ σ₂ hσ hpt; subst hm
        have hσeq : σ₂ = σ₁ := funext fun v => hpt v
        rw [hσeq]; exact hσ
      refine htr (by rw [hlen_succ, Nat.add_assoc]) _ _ _ hσ_snoc fun v => ?_
      have hlen_k' : (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length =
          (nonChildBefore bev a c k' (Nat.le_of_lt hk')).length := by
        have h1 := congrArg List.length (ordBefore_ordCut hlay bev hprov a c k' (Nat.le_of_lt hk'))
        simpa only [List.length_map] using h1
      have hnc := nonChildBefore_succ_cv bev a c k' hk'
      rw [his] at hnc; simp only [↓reduceIte] at hnc
      by_cases hlast : v.val = bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length
      · have hcast_last : v.cast (by rw [hlen_succ, Nat.add_assoc] : bev.fe.np + (ev.ordBefore (ordCut bev a c (k' + 1) hk)).length =
            bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length + 1) =
            Fin.last _ := Fin.ext hlast
        rw [hcast_last, show σ_snoc (Fin.last _) = .var (Fin.last (bev.fe.np + k')) from Fin.lastCases_last]
        apply congrArg Expr.var
        unfold ordToDefAuxRen
        have hnotlt : ¬ v.val < bev.fe.np := by omega
        simp only [hnotlt, ↓reduceDIte]
        apply Fin.ext
        have hidx : v.val - bev.fe.np = ((nonChildBefore bev a c k' (Nat.le_of_lt hk')).map (·.castSucc)).length := by
          rw [List.length_map]; omega
        simp only [hnc, hidx, Fin.val_last, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      · have hlt_prev : v.val < bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length := by
          have hvlt : v.val < bev.fe.np + ((ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length + 1) :=
            hlen_succ ▸ v.isLt
          omega
        let w : Var (bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length) :=
          ⟨v.val, hlt_prev⟩
        have hcast_w : v.cast (by rw [hlen_succ, Nat.add_assoc] : bev.fe.np + (ev.ordBefore (ordCut bev a c (k' + 1) hk)).length =
            bev.fe.np + (ev.ordBefore (ordCut bev a c k' (Nat.le_of_lt hk'))).length + 1) =
            w.castSucc := Fin.ext rfl
        rw [hcast_w, show σ_snoc w.castSucc = σ_prev w from Fin.lastCases_castSucc w]
        apply congrArg Expr.var
        unfold ordToDefAuxRen
        by_cases hv : v.val < bev.fe.np
        · simp only [hv, ↓reduceDIte, w, Fin.castSucc]; rfl
        · simp only [hv, ↓reduceDIte, w]
          apply Fin.ext
          have hlt_nc : v.val - bev.fe.np < ((nonChildBefore bev a c k' (Nat.le_of_lt hk')).map (·.castSucc)).length := by
            rw [List.length_map]; omega
          simp only [hnc, List.getElem_append_left hlt_nc, List.getElem_map, Fin.val_castSucc]

/-- `defAuxEnv`-level ordinary non-child field conversion (`ctor-valid.md` §2.3). -/
theorem aux_ordNonChild_defAux {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (his : auxIsChild P b syn bev a c f = false)
    (hO : ∃ O hO, (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).exit
      (evPos bev a c f) = .ordinary O hO) :
    let e := bev.entry a
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let e₀ := (collapseExpr P ev (evPos bev a c f).val (evPos bev a c f).isLt.le hO.choose).rename
      (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c f).symm))
    let ty_defAux :=
      ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
        (pubToDefAux P b syn bev).sigs
    (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)] ⊢
      ty_defAux ≡
        (e₀.rename (ordToDefAuxRen hlay bev hprov a c f.val (Nat.le_of_lt f.isLt))).map
          (baseToDefAux P b syn bev).sigs typ :=
  aux_ord_nonChild_step_cv hlay bev hprov a c f his
    (ordCtx_ren_wf hlay bev hprov a c f.val (Nat.le_of_lt f.isLt)) hO

/-- Ordinary non-child field witness (`ctor-valid.md` §2.3). -/
theorem aux_ordNonChild {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (his : auxIsChild P b syn bev a c f = false) :
    ∃ ty₀ : Expr P.ζ (blockSig P b syn bev).nlevels ((blockSig P b syn bev).nparams + f.val),
      TypeEqNoRec P.E (blockOf P b syn bev)
        ((nestedStates P b syn bev a).ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
        ((nestedStates P b syn bev a).substParams
          (((P.E.get (bev.entry a).η).block.ctors (bev.entry a).sort c).ordinary f).type)
        (ty₀.map (.step .refl)) ∧
      ty₀.avoidsVar (childAvoidMask (ι := blockSig P b syn bev)
        (auxIsChild P b syn bev a c) f.val 0 (Nat.le_of_lt f.isLt)) := by
  let j := Fin.natAdd b.types.length a
  let c_aux := c.cast (bev.dims_aux_ctors a)
  let g := wr bev a c f
  let g_ev := evPos bev a c f
  let ev := bev.ctor j c_aux
  have hsynOrd : syn.exits j c_aux g = .ordinary := by
    unfold auxIsChild at his
    cases hx : syn.exits j c_aux g with
    | ordinary => rfl
    | recursive _ _ => rw [hx] at his; simp at his
  have hO : ∃ O hO, ev.exit g_ev = .ordinary O hO := by
    have hE := bev.reads.2.2.1 j c_aux g
    dsimp only at hE
    rw [hsynOrd] at hE
    cases hx : (bev.ctor j c_aux).exit ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ with
    | ordinary O hO_c => exact ⟨O, hO_c, hx⟩
    | recursive _ _ _ _ _ _ => rw [hx] at hE; exact hE.elim
  have hconv := aux_ordNonChild_defAux hlay bev hprov a c f his hO
  have hnoRec := defAux_to_noRec_typeEq_cv hlay hconv
  rw [defAuxOrdCtx_to_ctorOrdCtx, primMap_unfoldDefAux_substParams_cv, primMap_unfoldDefAux_base_cv] at hnoRec
  let e₀ := (collapseExpr P ev g_ev.val g_ev.isLt.le hO.choose).rename
    (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c f).symm))
  let ty₀ := e₀.rename (ordToDefAuxRen hlay bev hprov a c f.val (Nat.le_of_lt f.isLt))
  refine ⟨ty₀, hnoRec, ?_⟩
  exact Expr.avoidsVar_rename (ordToDefAuxRen hlay bev hprov a c f.val (Nat.le_of_lt f.isLt))
    (fun v => ordToDefAuxRen_avoids hlay bev hprov a c f.val (Nat.le_of_lt f.isLt) 0 v) e₀

/-! ### 2.3b Positive child ordinary fields (`aux_ordChild`, `ctor-valid.md` §2.3) -/

private theorem expr_subst_var_eq_rename_cv {ζ : Sigs} {ℓ m n : Nat} (r : Ren m n) (e : Expr ζ ℓ m) :
    e.subst (fun v => .var (r v)) = e.rename r := by
  have h := Expr.rename_subst (Subst.id (ζ := ζ) (ℓ := ℓ) (n := n)) r e
  rw [Expr.subst_id] at h
  exact h.symm

private theorem ctx_take_refl_cv {ζ : Sigs} {ℓ n : Nat} :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ n (n + k)), Ctx.take Δ k le_rfl = Δ := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' A ih =>
    rw [Ctx.take_succ, ctx_take_snoc_le_cv Δ' A k' le_rfl, ih]
    exact congrArg _ (Ctx.proj_last Δ' A)

private theorem ren_liftN_id_cv {m : Nat} (hm : m = m) (k : Nat) :
    Ren.liftN (Fin.cast hm : Ren m m) k = Ren.id := by
  funext v; apply Fin.ext
  induction k with
  | zero => rfl
  | succ k' ih =>
    cases v using Fin.lastCases with
    | last =>
      change (Ren.lift (Ren.liftN (Fin.cast hm) k') (Fin.last (m + k'))).val = _
      simp [Ren.lift, Ren.id]
    | cast w =>
      change (Ren.lift (Ren.liftN (Fin.cast hm) k') w.castSucc).val = _
      simp only [Ren.lift, Fin.val_castSucc, show w.val < m + k' from w.isLt, ↓reduceDIte]
      exact ih w

private theorem ctx_renameN_id_cv {ζ : Sigs} {ℓ m : Nat} (hm : m = m) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)), Ctx.renameN (Fin.cast hm : Ren m m) Δ = Δ := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' t ih =>
    simp only [Ctx.renameN, ih, ren_liftN_id_cv hm k', Expr.rename_id]

private theorem ctx_renameN_take_cv {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (j : Nat) (hj : j ≤ k),
      Ctx.take (Ctx.renameN ρ Δ) j hj = Ctx.renameN ρ (Ctx.take Δ j hj) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; rfl
  | snoc k' Δ' t ih =>
    intro j hj
    by_cases hje : j = k' + 1
    · subst hje; rw [ctx_take_refl_cv, ctx_take_refl_cv]
    · have hjlt : j ≤ k' := by omega
      simp only [Ctx.renameN]
      rw [ctx_take_snoc_le_cv (Ctx.renameN ρ Δ') _ j hjlt, ctx_take_snoc_le_cv Δ' t j hjlt]
      exact ih j hjlt

private theorem ctx_renameN_proj_cv {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (j : Fin k),
      Ctx.proj j (Ctx.renameN ρ Δ) = (Ctx.proj j Δ).rename (ρ.liftN j.val) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro j; exact Fin.elim0 j
  | snoc k' Δ' t ih =>
    intro j
    by_cases hje : j.val = k'
    · have h2 : j = Fin.last k' := Fin.ext hje
      subst h2
      simp only [Ctx.renameN, Ctx.proj_last, Fin.val_last]
    · cases j with
      | mk jv hj =>
        simp only at hje
        change Ctx.proj (Fin.castSucc ⟨jv, by omega⟩) (Ctx.renameN ρ (Δ'.snoc t)) =
          (Ctx.proj (Fin.castSucc ⟨jv, by omega⟩) (Δ'.snoc t)).rename (ρ.liftN jv)
        simp only [Ctx.renameN, Ctx.proj_castSucc]
        exact ih ⟨jv, by omega⟩

private theorem ctx_renameN_map_cv {ζ ζ' : Sigs} {ℓ m n : Nat} (f : ζ ⟶ ζ') (ρ : Ren m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)),
      Ctx.map f (Ctx.renameN ρ Δ) = Ctx.renameN ρ (Ctx.map f Δ) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' t ih =>
    change (Ctx.map f (Ctx.renameN ρ Δ')).snoc ((t.rename (ρ.liftN k')).map f) =
      (Ctx.renameN ρ (Ctx.map f Δ')).snoc ((t.map f).rename (ρ.liftN k'))
    rw [ih, Expr.map_rename]

private theorem ctx_renameN_wf_cv {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat}
    {Γ₁ : Ctx ζ ℓ 0 m} {Γ₂ : Ctx ζ ℓ 0 n} {ρ : Ren m n}
    (hΓ₂ : E[Γ₂] ⊢ ok) (hρ : E[Γ₂] ⊢ (fun v => .var (ρ v)) ⊣ Γ₁) :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ m (m + k)},
      TeleWF E (fun _ => True) Γ₁ Δ →
      (E[Γ₂ ++ Ctx.renameN ρ Δ] ⊢ ok) ∧
      (E[Γ₂ ++ Ctx.renameN ρ Δ] ⊢ (fun v => .var (ρ.liftN k v)) ⊣ Γ₁ ++ Δ) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro _; exact ⟨hΓ₂, hρ⟩
  | snoc k' Δ' t ih =>
    intro hwf
    cases hwf with
    | snoc hΔ ht =>
      obtain ⟨hΓk, hσk⟩ := ih hΔ
      obtain ⟨u, _, htTy⟩ := ht
      have hsub := htTy.substitution hσk
      rw [expr_subst_var_eq_rename_cv] at hsub
      have hΓs : E[(Γ₂ ++ Ctx.renameN ρ Δ').snoc (t.rename (ρ.liftN k'))] ⊢ ok :=
        Tele.Forall.snoc hΓk ⟨u, hsub⟩
      have hlift := SubstEqR.lift ⟨u, htTy⟩ hσk
      rw [expr_subst_var_eq_rename_cv (r := ρ.liftN k')] at hlift
      have hfun : Subst.lift (fun v => (.var (ρ.liftN k' v) : Expr ζ ℓ (n + k'))) =
          (fun v => .var (ρ.liftN (k' + 1) v)) := by
        funext v
        cases v using Fin.lastCases with
        | last =>
          simp only [Subst.lift_last]
          change Expr.var (Fin.last (n + k')) = Expr.var (Ren.lift (ρ.liftN k') (Fin.last (m + k')))
          simp [Ren.lift]
        | cast j =>
          simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (ρ.liftN k' j).isLt, ↓reduceDIte]
          change Expr.var (Fin.castSucc (ρ.liftN k' j)) = Expr.var (Ren.lift (ρ.liftN k') j.castSucc)
          simp [Ren.lift, show j.val < m + k' from j.isLt]
      rw [hfun] at hlift
      exact ⟨hΓs, hlift⟩

private theorem ctx_pi_sort_cv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {body : Expr ζ ℓ (n + k)} {u : Level ℓ},
      (E[Γ ++ Δ] ⊢ ok) →
      (E[Γ ++ Δ] ⊢ body : .sort u) →
      ∃ uPi, E[Γ] ⊢ Ctx.pi body Δ : .sort uPi := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro body u _ hty; exact ⟨u, hty⟩
  | snoc k' Δ' A ih =>
    intro body u hΓ hty
    cases hΓ with
    | snoc hΓ' hA =>
      obtain ⟨uA, hATy⟩ := hA
      exact ih hΓ' (.forallEDF hATy hty hty)

private theorem defeq_apps_pi_cv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ 0 k} {ret : Expr ζ ℓ k} {f : Expr ζ ℓ n} {xs : Subst ζ ℓ k n},
      (E[Γ] ⊢ f : (Δ.pi ret).wkClosed) →
      (E[Γ] ⊢ xs ⊣ Δ) →
      E[Γ] ⊢ f.apps xs : ret.subst xs := by
  intro k Δ
  induction Δ with
  | nil =>
    intro ret f xs hf _
    rw [Expr.apps_zero]
    have hwk : ret.wkClosed (n := n) = ret.subst xs := by
      rw [Expr.wkClosed_eq_rename, ← expr_subst_var_eq_rename_cv]
      congr 1; funext v; exact Fin.elim0 v
    rwa [Ctx.pi, Tele.foldr, hwk] at hf
  | @snoc k' Δ' A ih =>
    intro ret f xs hf hxs
    rw [Expr.apps_last]
    have hpre_eq : xs.precomp (Ren.wkFrom k') = (fun v : Var k' => xs v.castSucc) :=
      funext fun v => by simp [Subst.precomp, Ren.wkFrom]
    have hxs' : E[Γ] ⊢ (fun v : Var k' => xs v.castSucc) ⊣ Δ' := fun v => by
      have hv := hxs v.castSucc
      rw [Ctx.get_castSucc, Expr.wk, Expr.wkFrom, Expr.rename_subst, hpre_eq] at hv
      exact hv
    have hf' := ih (ret := .forallE A ret) (xs := fun v => xs v.castSucc) hf hxs'
    have hlast := hxs (Fin.last k')
    have hget_last : (Ctx.get (Fin.last k') (Δ'.snoc A)).subst xs = A.subst (fun v => xs v.castSucc) := by
      simp only [Ctx.get, Fin.val_last, ↓reduceDIte]
      change (A.rename (Ren.wkFrom k')).subst xs = _
      rw [Expr.rename_subst, hpre_eq]
    rw [hget_last] at hlast
    have happ := app_typed_congr hf' hlast
    have hinst : (ret.subst (Subst.lift (fun v : Var k' => xs v.castSucc))).inst (xs (Fin.last k')) =
        ret.subst xs := by
      rw [Expr.inst, Expr.subst_subst]
      congr 1; funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.comp, Subst.lift_last, Subst.extend]
      | cast w =>
        simp only [Subst.comp, Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename_subst]
        have hcomp : Subst.precomp (Subst.extend Subst.id (xs (Fin.last k'))) (Ren.wkFrom n) = Subst.id := by
          funext u; simp [Subst.precomp, Subst.extend, Subst.id, Ren.wkFrom]
        rw [hcomp, Expr.subst_id]
    rwa [hinst] at happ

private theorem reads_abstractOne_freshVar_cv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    (n0 i : Nat) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ₁ φ₂ : Nat → Option (Var n)}
      {t : OpenTerm} {d : Nat} {e : Expr ζ ps.length n} (hn : n = n0 + 1 + d),
      t.ClosedAt d →
      φ₁ i = none → φ₂ i = some ⟨n0, by omega⟩ →
      (∀ y, y ≠ i → φ₂ y = φ₁ y) →
      Reads E .all ρ ps hnd Ξ φ₂ (OpenTerm.close priv t) e →
      Reads E .all ρ ps hnd Ξ φ₁
        (OpenTerm.close priv
          (t.mapVars (fun _ k => .bound k) (fun d' y => if y = i then .bound d' else .free y) d)) e := by
  intro n m Ξ φ₁ φ₂ t d e hn hcl hnone hhi hother hr
  induction t generalizing n m Ξ φ₁ φ₂ d e with
  | bound k => cases hr with | bound hlt => exact .bound hlt
  | free y =>
    simp only [OpenTermH.mapVars]
    cases hr with
    | free hy =>
      by_cases heq : y = i
      · subst heq
        rw [hhi] at hy; injection hy with hvar
        simp only [↓reduceIte, OpenTerm.close]
        have hidx : (⟨n - 1 - d, by omega⟩ : Var n) = ⟨n0, by omega⟩ := Fin.ext (by change n - 1 - d = n0; omega)
        rw [← hvar, ← hidx]
        exact .bound (by omega)
      · simp only [heq, ↓reduceIte, OpenTerm.close]
        rw [hother y heq] at hy
        exact .free hy
  | sort _ => cases hr with | sort hu => exact .sort hu
  | const _ _ => cases hr with | const hls hhd => exact .const hls hhd
  | natLit _ => cases hr with | natLit h => exact .natLit h
  | strLit _ => cases hr with | strLit h => exact .strLit h
  | app f a ihf iha =>
    cases hr with
    | app hf ha => exact .app (ihf hn hcl.1 hnone hhi hother hf) (iha hn hcl.2 hnone hhi hother ha)
  | lam t b iht ihb =>
    cases hr with
    | lam ht hb =>
      refine .lam (iht hn hcl.1 hnone hhi hother ht) (ihb (d := d + 1) (by omega) hcl.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | pi t b iht ihb =>
    cases hr with
    | pi ht hb =>
      refine .pi (iht hn hcl.1 hnone hhi hother ht) (ihb (d := d + 1) (by omega) hcl.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | letE t v b iht ihv ihb =>
    cases hr with
    | letE ht hv hb =>
      refine .letE (iht hn hcl.1 hnone hhi hother ht) (ihv hn hcl.2.1 hnone hhi hother hv)
        (ihb (d := d + 1) (by omega) hcl.2.2 ?_ ?_ ?_ hb)
      · simp [liftFree, hnone]
      · simp [liftFree, hhi]
      · intro y hy; simp [liftFree, hother y hy]
  | proj o idx s ihs =>
    cases hr with
    | proj hco hdec huniq hlt hfi hs hsty hok hgp =>
      exact .proj hco hdec huniq hlt hfi (ihs hn hcl hnone hhi hother hs) hsty hok hgp

private theorem reads_bindRaw_mk_cv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} {n : Nat} {Γ : Ctx ζ ps.length 0 n}
    {priv : Nat → Name} {xs : List Nat} (hxs : xs.length = n) :
    ∀ {bs : List OpenBinderT} {tail : OpenTerm}
      {Δ : Ctx ζ ps.length n (n + bs.length)} {e_tail : Expr ζ ps.length (n + bs.length)},
      (xs ++ bs.map Prod.fst).Nodup →
      (∀ p ∈ bs, p.2.ClosedAt 0) →
      tail.ClosedAt 0 →
      (∀ k : Fin bs.length,
        Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ.take k.val (Nat.le_of_lt k.isLt)))
          (localMapT (xs ++ (bs.take k.val).map Prod.fst) (n + k.val))
          (OpenTerm.close priv (bs[k]).2) (Δ.proj k)) →
      Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ))
        (localMapT (xs ++ bs.map Prod.fst) (n + bs.length))
        (OpenTerm.close priv tail) e_tail →
      Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n)
        (OpenTerm.close priv (OpenTermH.bindRaw false bs tail)) (Ctx.pi e_tail Δ)
  | [], tail, Δ, e_tail, _, _, _, _, hrt => by
    cases tele_nil_eq_cv Δ
    simpa [OpenTermH.bindRaw, Ctx.pi] using hrt
  | (i, A) :: rest, tail, Δ, e_tail, hnd_all, hbs_cl, htail_cl, hdoms, hrt => by
    have hlen_c : ((i, A) :: rest).length = 1 + rest.length := by simp [Nat.add_comm]
    let Δ_cast : Ctx ζ ps.length n (n + 1 + rest.length) := Δ.castEnd (by omega)
    obtain ⟨Δ₁, Δ₂, hsplit⟩ := ctx_split_cv (k₁ := 1) (k₂ := rest.length) Δ_cast
    obtain ⟨Δ₀, A_e, hΔ₁⟩ := tele_snoc_exists_cv Δ₁ (Nat.le_refl n)
    have hΔ₀ : Δ₀ = .nil := tele_nil_eq_cv Δ₀
    subst hΔ₀; subst hΔ₁
    have hA_eq : A_e = Δ.proj ⟨0, by simp⟩ := by
      have h1 := ctx_castEnd_proj_eq_cv hlen_c Δ ⟨0, by omega⟩
      have h2 : Δ.castEnd (congrArg (n + ·) hlen_c) =
          ((Tele.nil.snoc A_e : Ctx ζ ps.length n (n + 1)) ++ Δ₂).castEnd (Nat.add_assoc n 1 rest.length) := by
        rw [← hsplit, tele_castEnd_trans_cv]
      rw [h2] at h1
      have h3 := ctx_proj_append_left_cv (Tele.nil.snoc A_e : Ctx ζ ps.length n (n + 1)) Δ₂ ⟨0, by omega⟩
      have h4 : Ctx.proj ⟨0, by omega⟩ (Tele.nil.snoc A_e : Ctx ζ ps.length n (n + 1)) = A_e := rfl
      rw [h4] at h3
      exact h3.symm.trans h1
    have hrA : Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n)
        (OpenTerm.close priv A) A_e := by
      rw [hA_eq]
      simpa [Ctx.take_zero] using hdoms ⟨0, by simp⟩
    have hnd_rest : ((xs ++ [i]) ++ rest.map Prod.fst).Nodup := by
      simpa [List.append_assoc] using hnd_all
    have hxs_i : (xs ++ [i]).length = n + 1 := by simp [hxs]
    have hcast_eq : n + ((i, A) :: rest).length = n + 1 + rest.length := by simp; omega
    let e_tail' := e_tail.rename (Fin.cast hcast_eq)
    have hrt' : Reads E .all ρ ps hnd (.ofCtx (Γ.snoc A_e ++ Δ₂))
        (localMapT ((xs ++ [i]) ++ rest.map Prod.fst) (n + 1 + rest.length))
        (OpenTerm.close priv tail) e_tail' := by
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δx : Ctx ζ ps.length n m₁) (x : Expr ζ ps.length m₁) (ys : List Nat),
          Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δx)) (localMapT ys m₁) (OpenTerm.close priv tail) x →
          Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δx.castEnd h)) (localMapT ys m₂) (OpenTerm.close priv tail)
            (x.rename (Fin.cast h)) := by
        intro m₁ _ h _ _ _ hr; subst h
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id]; exact hr
      have h1 := hgo hcast_eq Δ e_tail ((xs ++ [i]) ++ rest.map Prod.fst) (by simpa [List.append_assoc] using hrt)
      change Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ_cast)) _ _ _ at h1
      rw [hsplit, ← Tele.append_assoc] at h1
      exact h1
    have hdoms' : ∀ k : Fin rest.length,
        Reads E .all ρ ps hnd (.ofCtx (Γ.snoc A_e ++ Δ₂.take k.val (Nat.le_of_lt k.isLt)))
          (localMapT ((xs ++ [i]) ++ (rest.take k.val).map Prod.fst) (n + 1 + k.val))
          (OpenTerm.close priv (rest[k]).2) (Δ₂.proj k) := by
      intro k
      have hk1 : 1 + k.val < ((i, A) :: rest).length := by simp; omega
      have hrk := hdoms ⟨1 + k.val, hk1⟩
      have hassoc : n + (1 + k.val) = n + 1 + k.val := (Nat.add_assoc n 1 k.val).symm
      have hcast_back : (Δ.castEnd (congrArg (n + ·) hlen_c) : Ctx ζ ps.length n (n + (1 + rest.length))) =
          ((Tele.nil.snoc A_e : Ctx ζ ps.length n (n + 1)) ++ Δ₂).castEnd (Nat.add_assoc n 1 rest.length) := by
        rw [← hsplit, tele_castEnd_trans_cv]
      have htr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂)
          (ΔL : Ctx ζ ps.length n m₁) (ΔR : Ctx ζ ps.length n m₂)
          (x : Expr ζ ps.length m₁) (y : Expr ζ ps.length m₂)
          (hΔ : ΔL.castEnd h = ΔR) (hx : x.rename (Fin.cast h) = y),
          Reads E .all ρ ps hnd (.ofCtx (Γ ++ ΔL))
            (localMapT ((xs ++ [i]) ++ (rest.take k.val).map Prod.fst) m₁)
            (OpenTerm.close priv (rest[k]).2) x →
          Reads E .all ρ ps hnd (.ofCtx (Γ ++ ΔR))
            (localMapT ((xs ++ [i]) ++ (rest.take k.val).map Prod.fst) m₂)
            (OpenTerm.close priv (rest[k]).2) y := by
        intro m₁ _ h _ _ _ _ hΔ hx hr; subst h; subst hΔ
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id] at hx; subst hx; exact hr
      have hrk_simp : Reads E .all ρ ps hnd (.ofCtx (Γ ++ Δ.take (1 + k.val) (Nat.le_of_lt hk1)))
          (localMapT ((xs ++ [i]) ++ (rest.take k.val).map Prod.fst) (n + (1 + k.val)))
          (OpenTerm.close priv (rest[k]).2) (Δ.proj ⟨1 + k.val, hk1⟩) := by
        have htake_l : ((i, A) :: rest).take (1 + k.val) = (i, A) :: rest.take k.val := by
          rw [Nat.add_comm 1 k.val]; rfl
        have hget_l : ((i, A) :: rest)[1 + k.val]'hk1 = rest[k] := by
          simp [Nat.add_comm 1 k.val]
        simp only [Fin.getElem_fin] at hrk
        rw [htake_l, hget_l] at hrk
        simpa [List.append_assoc] using hrk
      have hrk2 := htr hassoc (Δ.take (1 + k.val) (Nat.le_of_lt hk1))
        ((Tele.nil.snoc A_e : Ctx ζ ps.length n (n + 1)) ++ Δ₂.take k.val (Nat.le_of_lt k.isLt))
        (Δ.proj ⟨1 + k.val, hk1⟩) (Δ₂.proj k)
        (by
          have h1 := ctx_castEnd_take_eq_cv hlen_c Δ (1 + k.val) (by omega)
          rw [hcast_back] at h1
          rw [← h1]
          exact ctx_take_append_right_cv (Tele.nil.snoc A_e) Δ₂ k.val (Nat.le_of_lt k.isLt))
        (by
          have h1 := ctx_castEnd_proj_eq_cv hlen_c Δ ⟨1 + k.val, by omega⟩
          rw [hcast_back] at h1
          have h2 := ctx_proj_append_right_cv (Tele.nil.snoc A_e) Δ₂ k
          exact (congrArg (Expr.rename (Fin.cast hassoc)) h1.symm).trans h2)
        hrk_simp
      rwa [← Tele.append_assoc] at hrk2
    have hrec := reads_bindRaw_mk_cv (Γ := Γ.snoc A_e) (priv := priv) hxs_i hnd_rest
      (fun p hp => hbs_cl p (List.mem_cons_of_mem _ hp)) htail_cl hdoms' hrt'
    have hbody_cl : (OpenTermH.bindRaw false rest tail).ClosedAt 0 :=
      openTerm_closedAt_bindRaw (fun p hp => hbs_cl p (List.mem_cons_of_mem _ hp)) htail_cl
    have hi_not_xs : i ∉ xs := fun hm =>
      (List.nodup_append.mp hnd_all).2.2 i hm i (List.mem_cons_self ..) rfl
    have hnd1 : (xs ++ [i]).Nodup := by
      have h : xs ++ i :: rest.map Prod.fst = (xs ++ [i]) ++ rest.map Prod.fst := by simp [List.append_assoc]
      rw [List.map_cons, h, List.nodup_append] at hnd_all
      exact hnd_all.1
    have hpi_read : Reads E .all ρ ps hnd (.ofCtx Γ) (localMapT xs n)
        (OpenTerm.close priv (.pi A ((OpenTermH.bindRaw false rest tail).abstractOne i)))
        (.forallE A_e (Ctx.pi e_tail' Δ₂)) := by
      refine Reads.pi hrA ?_
      have hrec_abs := reads_abstractOne_freshVar_cv (n0 := n) (i := i) (d := 0)
        (φ₁ := liftFree (localMapT xs n)) (φ₂ := localMapT (xs ++ [i]) (n + 1))
        rfl hbody_cl
        (by simp [liftFree, localMapT, List.idxOf?_eq_none_iff.mpr hi_not_xs])
        (by
          unfold localMapT
          have hidx := list_idxOf?_eq_of_nodup_getElem_cv hnd1 (by simp [hxs] : n < (xs ++ [i]).length)
          simp only [List.getElem_append_right (by omega : xs.length ≤ n), hxs, Nat.sub_self, List.getElem_cons_zero] at hidx
          simp only [hidx, Nat.lt_succ_self, ↓reduceDIte])
        (fun y hy => by
          unfold liftFree localMapT
          cases hix : xs.idxOf? y with
          | none =>
            have hnot : y ∉ xs ++ [i] := by
              intro hm; rcases List.mem_append.mp hm with h1 | h2
              · exact List.idxOf?_eq_none_iff.mp hix h1
              · simp [hy] at h2
            simp [List.idxOf?_eq_none_iff.mpr hnot]
          | some k =>
            have hlt := (List.idxOf?_eq_some_iff.mp hix).1
            have hget := (List.idxOf?_eq_some_iff.mp hix).2.1
            have hidx := list_idxOf?_eq_of_nodup_getElem_cv hnd1 (by simp; omega : k < (xs ++ [i]).length)
            simp only [List.getElem_append_left hlt, hget] at hidx
            simp only [hidx, show k < n by omega, show k < n + 1 by omega, ↓reduceDIte, Option.map_some]
            rfl)
        hrec
      exact hrec_abs
    have hpi_eq : Expr.forallE A_e (Ctx.pi e_tail' Δ₂) = Ctx.pi e_tail Δ := by
      change Ctx.pi (Ctx.pi e_tail' Δ₂) (Tele.nil.snoc A_e) = Ctx.pi e_tail Δ
      rw [← ctx_pi_append_cv, ← hsplit, ctx_castEnd_pi_cv]
    rwa [hpi_eq] at hpi_read

private theorem typeEqR_forallE_body_cv {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {uA : Level ℓ} {B₁ B₂ : Expr ζ ℓ (n + 1)}
    (hA : DefeqR E K Γ A A (.sort uA))
    (hB : TypeEqR E K (Γ.snoc A) B₁ B₂) :
    TypeEqR E K Γ (.forallE A B₁) (.forallE A B₂) := by
  induction hB with
  | single h =>
    obtain ⟨u, hdeq⟩ := h
    exact .single ⟨.imax uA u, .forallEDF hA hdeq hdeq⟩
  | tail _ h ih =>
    obtain ⟨u, hdeq⟩ := h
    exact ih.trans (.single ⟨.imax uA u, .forallEDF hA hdeq hdeq⟩)

private theorem ctx_pi_typeEq_noRec_cv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} :
    ∀ {k : Nat} {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n (n + k)} {B₁ B₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + k)},
      (∀ j : Fin k, ∃ u, DefeqNoRec E₀ I (Γ ++ Ctx.take Δ j.val (Nat.le_of_lt j.isLt))
        (Ctx.proj j Δ) (Ctx.proj j Δ) (.sort u)) →
      TypeEqNoRec E₀ I (Γ ++ Δ) B₁ B₂ →
      TypeEqNoRec E₀ I Γ (Ctx.pi B₁ Δ) (Ctx.pi B₂ Δ) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro _ _ _ hB; exact hB
  | snoc k' Δ' A ih =>
    intro B₁ B₂ hΔ hB
    obtain ⟨uA, hATy⟩ := hΔ (Fin.last k')
    simp only [Fin.val_last, Ctx.proj_last] at hATy
    have htake_k : Ctx.take (Δ'.snoc A) k' (Nat.le_succ k') = Δ' := by
      rw [ctx_take_snoc_le_cv Δ' A k' le_rfl, ctx_take_refl_cv]
    rw [htake_k] at hATy
    have hΔ' : ∀ j : Fin k', ∃ u, DefeqNoRec E₀ I (Γ ++ Ctx.take Δ' j.val (Nat.le_of_lt j.isLt))
        (Ctx.proj j Δ') (Ctx.proj j Δ') (.sort u) := fun j => by
      have hj := hΔ j.castSucc
      simp only [Fin.val_castSucc, Ctx.proj_castSucc] at hj
      rwa [ctx_take_snoc_le_cv Δ' A j.val (Nat.le_of_lt j.isLt)] at hj
    exact ih hΔ' (typeEqR_forallE_body_cv hATy hB)

private theorem primMap_unfoldDefAux_pi_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ n : Nat} :
    ∀ {k : Nat} (Δ : Ctx (defAuxSigs P b syn) ℓ n (n + k)) (body : Expr (defAuxSigs P b syn) ℓ (n + k)),
      primMap P b syn bev (unfoldDefAux P b syn bev (Ctx.pi body Δ)) =
        Ctx.pi (primMap P b syn bev (unfoldDefAux P b syn bev body))
          (primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev Δ)) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro _; rfl
  | snoc k' Δ' A ih =>
    intro body
    exact ih (.forallE A body)

private theorem primMap_unfoldDefAux_baseCtx_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ n : Nat} :
    ∀ {k : Nat} (Δ : Ctx P.ζ ℓ n (n + k)),
      primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev (Δ.map (baseToDefAux P b syn bev).sigs)) =
        Δ.map (.step .refl) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' A ih =>
    change (primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev (Ctx.map (baseToDefAux P b syn bev).sigs Δ'))).snoc
        (primMap P b syn bev (unfoldDefAux P b syn bev (A.map (baseToDefAux P b syn bev).sigs))) =
      (Ctx.map (.step .refl) Δ').snoc (A.map (.step .refl))
    rw [ih, primMap_unfoldDefAux_base_cv]

private theorem primMap_unfoldDefAux_apps_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ n : Nat} :
    ∀ {k : Nat} (f : Expr (defAuxSigs P b syn) ℓ n) (xs : Fin k → Expr (defAuxSigs P b syn) ℓ n),
      primMap P b syn bev (unfoldDefAux P b syn bev (f.apps xs)) =
        (primMap P b syn bev (unfoldDefAux P b syn bev f)).apps
          (fun i => primMap P b syn bev (unfoldDefAux P b syn bev (xs i)))
  | 0, f, xs => by simp only [Expr.apps_zero]
  | k + 1, f, xs => by
    rw [Expr.apps_last, Expr.apps_last]
    change Expr.app (primMap P b syn bev (unfoldDefAux P b syn bev (f.apps (fun i => xs i.castSucc)))) _ = _
    rw [primMap_unfoldDefAux_apps_cv f (fun i => xs i.castSucc)]
    rfl

private theorem primMap_unfoldDefAux_targetHead_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {n : Nat}
    (t' : Fin (b.types.length + syn.registry.length)) :
    let e_hd : Expr (defAuxSigs P b syn) syn.universes.length n :=
      match toSortIdx b.types.length syn.registry.length t' with
      | .inl s' => .const ((famAxHeadOf P.ζ syn.universes.length b.types.length s').map
          (pubToDefAux P b syn bev).sigs) Level.param
      | .inr k' => .const (defAuxHead P b syn k') Level.param
    primMap P b syn bev (unfoldDefAux P b syn bev e_hd) =
      (extTerm P b syn bev t' Level.param).wkClosed (n := n) := by
  intro e_hd
  cases t' using Fin.addCases with
  | left s' =>
    have hts := toSortIdx_castAdd b.types.length syn.registry.length s'
    dsimp only [e_hd]; rw [hts]; dsimp only
    unfold extTerm; rw [hts]; dsimp only
    have hpub : (pubToDefAux P b syn bev).sigs =
        defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length :=
      sigsPrefix_eq _ _
    rw [hpub]
    change primMap P b syn bev (unfoldDefAux P b syn bev
      ((Expr.const (famAxHeadOf P.ζ syn.universes.length b.types.length s') Level.param).map
        (defAuxSigPre _ syn.universes.length syn.registry.length))) = _
    rw [unfoldDefAux_pub_pre]
    unfold primMap
    simp only [axMap, classifyFamAxHead_fam]
  | right k' =>
    have hts := toSortIdx_natAdd b.types.length syn.registry.length k'
    dsimp only [e_hd]; rw [hts]; dsimp only
    unfold extTerm; rw [hts]; dsimp only
    have hcls : classifyDefAuxHead syn.registry.length (defAuxHead P b syn k') = .inr ⟨k', rfl⟩ := by
      have hgo : ∀ (r : Nat) (a : Fin r),
          classifyDefAuxHead (ζ := famAxSigs P.ζ syn.universes.length b.types.length)
            (ℓ := syn.universes.length) r (defAuxHeadAux _ _ r a) = .inr ⟨a, rfl⟩ := by
        intro r; induction r with
        | zero => intro a; exact Fin.elim0 a
        | succ r' ih =>
          intro a
          unfold defAuxHeadAux
          by_cases he : a.val = r'
          · simp only [he, ↓reduceDIte]
            rcases a with ⟨av, hlt⟩; simp only at he; subst he
            rfl
          · simp only [he, ↓reduceDIte, classifyDefAuxHead]
            rw [ih ⟨a.val, by omega⟩]
            rfl
      exact hgo syn.registry.length k'
    simp only [unfoldDefAux, hcls]
    have hwk := primMap_restoreMap_eq_extMap P b syn bev
      ((Expr.const (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (Fin.natAdd b.types.length k')) Level.param : Expr _ syn.universes.length n))
    simp only [restoreMap, extMap, axMap, classifyFamAxHead_fam] at hwk
    unfold extTerm at hwk; rw [hts] at hwk
    exact hwk

private theorem defAuxEnv_get_aux_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (k' : Fin syn.registry.length) :
    ((defAuxEnv P b syn bev).get (defAuxHead P b syn k')).constType =
      (bev.fe.teleTypes (Fin.natAdd b.types.length k')).map (baseToDefAux P b syn bev).sigs := by
  have hgo : ∀ (r : Nat) (hr : r ≤ syn.registry.length) (a : Fin r),
      let a' : Fin syn.registry.length := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hr⟩
      ((defAuxEnvAux P b syn bev r hr).get (defAuxHeadAux _ syn.universes.length r a)).constType =
        ((bev.fe.teleTypes (Fin.natAdd b.types.length a')).map
          (famAxPrefix P.ζ syn.universes.length b.types.length)).map
          (defAuxSigPre _ syn.universes.length r) := by
    intro r; induction r with
    | zero => intro _ a; exact Fin.elim0 a
    | succ r' ih =>
      intro hr a
      unfold defAuxHeadAux
      by_cases he : a.val = r'
      · simp only [he, ↓reduceDIte]
        rcases a with ⟨av, hlt⟩; simp only at he; subst av
        change ((((bev.fe.teleTypes (Fin.natAdd b.types.length ⟨r', hr⟩)).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)).map
            (defAuxSigPre _ syn.universes.length r')).map (.step .refl)) = _
        have hcomp : (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length r').trans
            (.step .refl) = defAuxSigPre _ syn.universes.length (r' + 1) := rfl
        rw [← hcomp]
        exact ((Expr.functor syn.universes.length _).map_comp_apply _ _ _).symm
      · simp only [he, ↓reduceDIte]
        have hprev := ih (Nat.le_of_succ_le hr) ⟨a.val, by omega⟩
        change (Entry.map (.step .refl) ((defAuxEnvAux P b syn bev r' (Nat.le_of_succ_le hr)).get _)).constType = _
        have hct : ∀ (en : Metalean.Entry (defAuxSigsAux (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length r')
              (.const .def syn.universes.length)),
            (Metalean.Entry.map (Sigs.Prefix.step (sig := .const .def syn.universes.length) .refl) en).constType =
              en.constType.map (Sigs.Prefix.step (sig := .const .def syn.universes.length) .refl) :=
          fun en => by cases en; simp [Metalean.Entry.map, Metalean.Entry.constType]
        rw [hct, hprev]
        have hcomp : (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length r').trans
            (.step .refl) = defAuxSigPre _ syn.universes.length (r' + 1) := rfl
        rw [← hcomp]
        exact ((Expr.functor syn.universes.length _).map_comp_apply _ _ _).symm
  have h1 := hgo syn.registry.length le_rfl k'
  change ((defAuxEnv P b syn bev).get (defAuxHead P b syn k')).constType = _ at h1
  have hpub : (pubToDefAux P b syn bev).sigs =
      defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length :=
    sigsPrefix_eq _ _
  rw [h1, ← hpub]
  have hpre : (baseToDefAux P b syn bev).sigs =
      (famAxPrefix P.ζ syn.universes.length b.types.length).trans (pubToDefAux P b syn bev).sigs :=
    sigsPrefix_eq _ _
  rw [hpre]
  exact ((Expr.functor syn.universes.length _).map_comp_apply _ _ _).symm

private theorem sortType_eq_nestedTarget_sortExpr_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (k arity : Nat)
    (tgt : Sum (Fin b.types.length) (Fin syn.registry.length))
    (indices₀ : Fin (NestedTarget.nindices (nestedStates P b syn bev) tgt) →
      Expr P.ζ syn.universes.length (bev.fe.np + k + arity)) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    (E'.get .here).block.sortType .here tgt Level.param
      (fun p : Fin bev.fe.np => .var ⟨p.val, by omega⟩)
      (fun i : Fin ((blockSig P b syn bev).allNindices tgt) =>
        (indices₀ (i.cast (by
          cases tgt with
          | inl s' => rfl
          | inr k' => exact (bev.entry k').nidx_eq.symm))).map (.step .refl)) =
    NestedTarget.sortExpr (nestedStates P b syn bev) k arity tgt indices₀ := by
  intro I E'
  cases tgt with
  | inl s' => rfl
  | inr k' =>
    dsimp only [NestedTarget.sortExpr, Inductive.sortType, I, E', Env.get, nestedStates, NestedState.ofAux]
    have hlv : (Inductive.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) (blockOf P b syn bev)).auxLevels k' Level.param =
        (bev.entry k').us := by
      funext j
      simp only [Inductive.auxLevels, Inductive.map, AuxSort.map, blockOf]
      apply Level.ext; intro ν; rw [Level.eval_inst]; rfl
    have hpar : (Inductive.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) (blockOf P b syn bev)).auxParams .here k' Level.param
          (fun p : Fin bev.fe.np => .var ⟨p.val, by omega⟩) =
        (fun q => ((auxParams P b syn bev k' q).wkN k).wkN arity) := by
      have hwkN_ren : ∀ {m : Nat} (d : Nat) (x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length m),
          x.wkN d = x.rename (Fin.castLE (Nat.le_add_right m d)) := by
        intro m d; induction d with
        | zero =>
          intro x
          have hid : (Fin.castLE (Nat.le_add_right m 0) : Ren m (m + 0)) = Ren.id := funext fun _ => rfl
          rw [hid, Expr.rename_id]; rfl
        | succ d' ih =>
          intro x
          change (x.wkN d').wk = _
          rw [ih x, Expr.wk, Expr.wkFrom, Expr.rename_rename]
          congr 1; funext v; apply Fin.ext
          simp [Ren.comp, Ren.wkFrom, show v.val < m + d' by omega]
      funext q
      change Expr.subst (fun p : Fin bev.fe.np => .var ⟨p.val, by omega⟩)
          ((((auxParams P b syn bev k' q).mapHead _).instSelf .here){(Level.param : Param syn.universes.length → Level syn.universes.length)}) =
        ((auxParams P b syn bev k' q).wkN k).wkN arity
      rw [Expr.instSelf_liftSelf_step, Expr.instL_param, expr_subst_var_eq_rename_cv,
        hwkN_ren k, hwkN_ren arity, Expr.rename_rename]
      congr 1
    change Expr.ind _ _ _ _ _ = Expr.ind _ _ _ _ _
    congr 1

private theorem localMapT_liftN_cv {m₁ m₂ d : Nat} {xs₁ xs₂ extra : List Nat} {r : Ren m₁ m₂}
    (h1 : xs₁.length = m₁) (h2 : xs₂.length = m₂) (hex : extra.length = d)
    (hnd₁ : (xs₁ ++ extra).Nodup) (hnd₂ : (xs₂ ++ extra).Nodup)
    (hbase : ∀ y v, localMapT xs₁ m₁ y = some v → localMapT xs₂ m₂ y = some (r v)) :
    ∀ y v, localMapT (xs₁ ++ extra) (m₁ + d) y = some v →
      localMapT (xs₂ ++ extra) (m₂ + d) y = some (r.liftN d v) := by
  have hlift_lt : ∀ (k : Nat) (v : Var (m₁ + k)) (hv : v.val < m₁),
      (r.liftN k v).val = (r ⟨v.val, hv⟩).val := by
    intro k; induction k with
    | zero => intro v hv; rfl
    | succ k' ih =>
      intro v hv
      cases v using Fin.lastCases with
      | last =>
        have hv' : m₁ + k' < m₁ := hv
        omega
      | cast w =>
        simp only [Fin.val_castSucc] at hv
        change (Ren.lift (r.liftN k') w.castSucc).val = _
        have hwlt : w.val < m₁ + k' := w.isLt
        simp only [Ren.lift, Fin.val_castSucc, hwlt, ↓reduceDIte]
        exact ih w hv
  have hlift_ge : ∀ (k : Nat) (v : Var (m₁ + k)) (hv : m₁ ≤ v.val),
      (r.liftN k v).val = m₂ + (v.val - m₁) := by
    intro k; induction k with
    | zero => intro v hv; omega
    | succ k' ih =>
      intro v hv
      cases v using Fin.lastCases with
      | last =>
        change (Ren.lift (r.liftN k') (Fin.last (m₁ + k'))).val = _
        have hnot : ¬ (m₁ + k' < m₁ + k') := Nat.lt_irrefl _
        simp only [Ren.lift, Fin.val_last, hnot, ↓reduceDIte]
        have hadd : m₁ + k' - m₁ = k' := Nat.add_sub_cancel_left m₁ k'
        change m₂ + k' = m₂ + ((m₁ + k') - m₁)
        rw [hadd]
      | cast w =>
        simp only [Fin.val_castSucc] at hv
        change (Ren.lift (r.liftN k') w.castSucc).val = _
        have hwlt : w.val < m₁ + k' := w.isLt
        simp only [Ren.lift, Fin.val_castSucc, hwlt, ↓reduceDIte]
        exact ih w hv
  intro y v hloc
  unfold localMapT at hloc ⊢
  cases hidx : (xs₁ ++ extra).idxOf? y with
  | none => rw [hidx] at hloc; cases hloc
  | some idx =>
    rw [hidx] at hloc
    have hidx_lt : idx < (xs₁ ++ extra).length := (List.idxOf?_eq_some_iff.mp hidx).1
    have hget : (xs₁ ++ extra)[idx]'hidx_lt = y := (List.idxOf?_eq_some_iff.mp hidx).2.1
    have hlt_md : idx < m₁ + d := by simp only [List.length_append, h1, hex] at hidx_lt; exact hidx_lt
    simp only [hlt_md, ↓reduceDIte, Option.some.injEq] at hloc
    subst hloc
    by_cases hlt1 : idx < m₁
    · have hget1 : xs₁[idx]'(by omega) = y := by
        rw [List.getElem_append_left (by omega)] at hget; exact hget
      have hidx1 : xs₁.idxOf? y = some idx := by
        have h := list_idxOf?_eq_of_nodup_getElem_cv (List.nodup_append.mp hnd₁).1 (by omega : idx < xs₁.length)
        rwa [hget1] at h
      have hb := hbase y ⟨idx, hlt1⟩ (by unfold localMapT; simp [hidx1, hlt1])
      unfold localMapT at hb
      cases hidx2 : xs₂.idxOf? y with
      | none => rw [hidx2] at hb; cases hb
      | some j2 =>
        rw [hidx2] at hb
        have hj2_lt : j2 < xs₂.length := (List.idxOf?_eq_some_iff.mp hidx2).1
        have hget2 : xs₂[j2]'hj2_lt = y := (List.idxOf?_eq_some_iff.mp hidx2).2.1
        have hj2_m2 : j2 < m₂ := by omega
        simp only [hj2_m2, ↓reduceDIte, Option.some.injEq] at hb
        have hget_app : (xs₂ ++ extra)[j2]'(by simp [h2, hex]; omega) = y := by
          rw [List.getElem_append_left hj2_lt]; exact hget2
        have hidx_app := list_idxOf?_eq_of_nodup_getElem_cv hnd₂ (by simp [h2, hex]; omega : j2 < (xs₂ ++ extra).length)
        rw [hget_app] at hidx_app
        simp only [hidx_app, show j2 < m₂ + d by omega, ↓reduceDIte, Option.some.injEq]
        apply Fin.ext
        rw [hlift_lt d ⟨idx, hlt_md⟩ hlt1, ← congrArg Fin.val hb]
    · have hge1 : m₁ ≤ idx := Nat.le_of_not_lt hlt1
      have hget_ex : extra[idx - m₁]'(by omega) = y := by
        have h1' : xs₁.length ≤ idx := by omega
        rw [List.getElem_append_right h1'] at hget
        simpa only [h1] using hget
      have hget_app : (xs₂ ++ extra)[m₂ + (idx - m₁)]'(by simp [h2, hex]; omega) = y := by
        rw [List.getElem_append_right (by omega : xs₂.length ≤ m₂ + (idx - m₁))]
        simpa only [h2, Nat.add_sub_cancel_left] using hget_ex
      have hidx_app := list_idxOf?_eq_of_nodup_getElem_cv hnd₂
        (by simp [h2, hex]; omega : m₂ + (idx - m₁) < (xs₂ ++ extra).length)
      rw [hget_app] at hidx_app
      simp only [hidx_app, show m₂ + (idx - m₁) < m₂ + d by omega, ↓reduceDIte, Option.some.injEq]
      apply Fin.ext
      rw [hlift_ge d ⟨idx, hlt_md⟩ hge1]

private theorem teleWF_take_cv {ζ : Sigs} {E : Env ζ} {ℓ m : Nat} {Q : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 m} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ m (m + k)},
      TeleWF E Q Γ Δ → ∀ (d : Nat) (hd : d ≤ k), TeleWF E Q Γ (Ctx.take Δ d hd) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro _ d hd; obtain rfl : d = 0 := Nat.le_zero.mp hd; exact .nil
  | snoc k' Δ' A ih =>
    intro h d hd
    by_cases hde : d = k' + 1
    · subst hde; rwa [ctx_take_refl_cv]
    · cases h with
      | snoc hΔ' _ =>
        rw [ctx_take_snoc_le_cv Δ' A d (by omega)]
        exact ih hΔ' d (by omega)

private theorem ctx_map_take_cv {ζ ζ' : Sigs} {ℓ m : Nat} (f : ζ ⟶ ζ') :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (d : Nat) (hd : d ≤ k),
      Ctx.take (Ctx.map f Δ) d hd = Ctx.map f (Ctx.take Δ d hd) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro d hd; obtain rfl : d = 0 := Nat.le_zero.mp hd; rfl
  | snoc k' Δ' A ih =>
    intro d hd
    by_cases hde : d = k' + 1
    · subst hde; rw [ctx_take_refl_cv, ctx_take_refl_cv]
    · change Ctx.take ((Ctx.map f Δ').snoc (A.map f)) d hd = _
      rw [ctx_take_snoc_le_cv (Ctx.map f Δ') (A.map f) d (by omega),
        ctx_take_snoc_le_cv Δ' A d (by omega)]
      exact ih d (by omega)

private theorem ctx_map_proj_cv {ζ ζ' : Sigs} {ℓ m : Nat} (f : ζ ⟶ ζ') :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (j : Fin k),
      Ctx.proj j (Ctx.map f Δ) = (Ctx.proj j Δ).map f := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro j; exact Fin.elim0 j
  | snoc k' Δ' A ih =>
    intro j
    by_cases hje : j.val = k'
    · have h2 : j = Fin.last k' := Fin.ext hje
      subst h2
      change Ctx.proj (Fin.last k') ((Ctx.map f Δ').snoc (A.map f)) = (Ctx.proj (Fin.last k') (Δ'.snoc A)).map f
      rw [Ctx.proj_last, Ctx.proj_last]
    · cases j with
      | mk jv hj =>
        simp only at hje
        have hj' : jv < k' := by omega
        change Ctx.proj (Fin.castSucc ⟨jv, hj'⟩) ((Ctx.map f Δ').snoc (A.map f)) =
          (Ctx.proj (Fin.castSucc ⟨jv, hj'⟩) (Δ'.snoc A)).map f
        rw [Ctx.proj_castSucc, Ctx.proj_castSucc]
        exact ih ⟨jv, hj'⟩

private theorem teleTake_eq_ctx_take_cv {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n))
    (g : Nat) (hg : g ≤ n) :
    teleTake Φ g hg = Ctx.take Φ g hg := by
  induction Φ using Tele.addInduction with
  | nil => obtain rfl : g = 0 := Nat.le_zero.mp hg; rfl
  | snoc k' Δ' A ih =>
    by_cases hge : g = k' + 1
    · subst hge
      rw [ctx_take_refl_cv]
      unfold teleTake
      have h0 : k' + 1 - (k' + 1) = 0 := Nat.sub_self _
      have hgo : ∀ (d : Nat) (hd : d = 0) (T : Ctx ζ ℓ a (a + (k' + 1) + d)),
          (Tele.split (Nat.le_add_right a (k' + 1)) d T).1 = T.castEnd (by omega) := by
        intro d hd T; subst hd; rfl
      rw [hgo _ h0]
      exact tele_castEnd_trans_cv _ _ (Δ'.snoc A)
    · rw [ctx_take_snoc_le_cv Δ' A g (by omega), ← ih (by omega)]
      unfold teleTake
      have hsub : k' + 1 - g = (k' - g) + 1 := by omega
      have hgo : ∀ (d₁ d₂ : Nat) (hd : d₁ = d₂ + 1) (Δ₀ : Ctx ζ ℓ a (a + g + d₂))
          (B : Expr ζ ℓ (a + g + d₂)) (hcast : a + g + d₂ + 1 = a + g + d₁),
          (Tele.split (Nat.le_add_right a g) d₁ ((Δ₀.snoc B).castEnd hcast)).1 =
            (Tele.split (Nat.le_add_right a g) d₂ Δ₀).1 := by
        intro d₁ d₂ hd Δ₀ B hcast; subst hd; rfl
      have hsn := tele_snoc_castEnd_cv (show a + k' = a + g + (k' - g) by omega) Δ' A
      have hcast2 : ((Δ'.snoc A).castEnd (show a + (k' + 1) = a + g + (k' + 1 - g) by omega)) =
          (((Δ'.castEnd (show a + k' = a + g + (k' - g) by omega)).snoc
            (A.rename (Fin.cast (show a + k' = a + g + (k' - g) by omega)))).castEnd (by omega)) := by
        rw [← hsn, tele_castEnd_trans_cv]
      rw [hcast2]
      exact hgo _ _ hsub _ _ _

private theorem teleAt_eq_ctx_proj_cv {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n))
    (g : Fin n) :
    teleAt Φ g = Ctx.proj g Φ := by
  induction Φ using Tele.addInduction with
  | nil => exact Fin.elim0 g
  | snoc k' Δ' A ih =>
    by_cases hge : g.val = k'
    · have h2 : g = Fin.last k' := Fin.ext hge
      subst h2
      unfold teleAt
      simp only [Fin.val_last]
      rw [teleTake_eq_ctx_take_cv, ctx_take_refl_cv, Ctx.proj_last]
      rfl
    · cases g with
      | mk gv hg =>
        simp only at hge
        have hg' : gv < k' := by omega
        change teleAt (Δ'.snoc A) ⟨gv, hg⟩ = Ctx.proj (Fin.castSucc ⟨gv, hg'⟩) (Δ'.snoc A)
        rw [Ctx.proj_castSucc, ← ih ⟨gv, hg'⟩]
        unfold teleAt
        rw [teleTake_eq_ctx_take_cv, teleTake_eq_ctx_take_cv,
          ctx_take_snoc_le_cv Δ' A (gv + 1) (by omega)]
        rfl

private theorem teleWF_proj_sort_cv {ζ : Sigs} {E : Env ζ} {ℓ m : Nat} {Q : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 m} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ m (m + k)},
      (E[Γ] ⊢ ok) →
      TeleWF E Q Γ Δ →
      ∀ (j : Fin k), ∃ u, E[Γ ++ Ctx.take Δ j.val (Nat.le_of_lt j.isLt)] ⊢ Ctx.proj j Δ : .sort u := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro _ _ j; exact Fin.elim0 j
  | snoc k' Δ' A ih =>
    intro hΓ hwf j
    cases hwf with
    | snoc hΔ' hA =>
      by_cases hje : j.val = k'
      · have h2 : j = Fin.last k' := Fin.ext hje
        subst h2
        obtain ⟨uA, _, hATy⟩ := hA
        refine ⟨uA, ?_⟩
        simp only [Fin.val_last, Ctx.proj_last]
        rwa [ctx_take_snoc_le_cv Δ' A k' le_rfl, ctx_take_refl_cv]
      · cases j with
        | mk jv hj =>
          simp only at hje
          have hj' : jv < k' := by omega
          have hsn := ctx_take_snoc_le_cv Δ' A jv (Nat.le_of_lt hj')
          change ∃ u, E[Γ ++ Ctx.take (Δ'.snoc A : Ctx ζ ℓ m (m + (k' + 1))) jv (Nat.le_of_lt hj)] ⊢
            Ctx.proj (Fin.castSucc ⟨jv, hj'⟩) (Δ'.snoc A) : .sort u
          rw [hsn, Ctx.proj_castSucc]
          exact ih hΓ hΔ' ⟨jv, hj'⟩

private theorem ctxWF_tele_proj_sort_cv {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    {Γ : Ctx ζ ℓ 0 m} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ m (m + k)},
      (E[Γ ++ Δ] ⊢ ok) →
      ∀ (j : Fin k), ∃ u, E[Γ ++ Ctx.take Δ j.val (Nat.le_of_lt j.isLt)] ⊢ Ctx.proj j Δ : .sort u := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro _ j; exact Fin.elim0 j
  | snoc k' Δ' A ih =>
    intro hΓ j
    cases hΓ with
    | snoc hΓ' hA =>
      by_cases hje : j.val = k'
      · have h2 : j = Fin.last k' := Fin.ext hje
        subst h2
        obtain ⟨uA, hATy⟩ := hA
        refine ⟨uA, ?_⟩
        simp only [Fin.val_last, Ctx.proj_last]
        rwa [ctx_take_snoc_le_cv Δ' A k' le_rfl, ctx_take_refl_cv]
      · cases j with
        | mk jv hj =>
          simp only at hje
          have hj' : jv < k' := by omega
          have hsn := ctx_take_snoc_le_cv Δ' A jv (Nat.le_of_lt hj')
          change ∃ u, E[Γ ++ Ctx.take (Δ'.snoc A : Ctx ζ ℓ m (m + (k' + 1))) jv (Nat.le_of_lt hj)] ⊢
            Ctx.proj (Fin.castSucc ⟨jv, hj'⟩) (Δ'.snoc A) : .sort u
          rw [hsn, Ctx.proj_castSucc]
          exact ih hΓ' ⟨jv, hj'⟩

private theorem collapseTele_take_cv (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf) :
    ∀ {k : Nat} (Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m) (fe.np + m + k))
      (d : Nat) (hd : d ≤ k),
      collapseTele P ev m hm (Ctx.take Δ d hd) = Ctx.take (collapseTele P ev m hm Δ) d hd := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro d hd; obtain rfl : d = 0 := Nat.le_zero.mp hd; rfl
  | snoc k' Δ' A ih =>
    intro d hd
    by_cases hde : d = k' + 1
    · subst hde; rw [ctx_take_refl_cv, ctx_take_refl_cv]
    · rw [ctx_take_snoc_le_cv Δ' A d (by omega), ih d (by omega)]
      unfold collapseTele
      change _ = Ctx.take ((Ctx.substN (collapseSubst P ev m hm) k' (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ')).snoc _) d hd
      rw [ctx_take_snoc_le_cv _ _ d (by omega)]

private theorem collapseTele_proj_cv (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) (m : Nat) (hm : m ≤ ev.nf) :
    ∀ {k : Nat} (Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m) (fe.np + m + k)) (i : Fin k),
      (axMap Sigs.Prefix.refl (collapseTerm P fe) (Ctx.proj i Δ)).subst ((collapseSubst P ev m hm).liftN i.val) =
        Ctx.proj i (collapseTele P ev m hm Δ) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro i; exact Fin.elim0 i
  | snoc k' Δ' A ih =>
    intro i
    by_cases hie : i.val = k'
    · have h2 : i = Fin.last k' := Fin.ext hie
      subst h2
      change (axMap Sigs.Prefix.refl (collapseTerm P fe) (Ctx.proj (Fin.last k') (Δ'.snoc A))).subst
          ((collapseSubst P ev m hm).liftN k') =
        Ctx.proj (Fin.last k') ((Ctx.substN (collapseSubst P ev m hm) k'
          (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ')).snoc _)
      rw [Ctx.proj_last, Ctx.proj_last]
    · cases i with
      | mk iv hi =>
        simp only at hie
        have hi' : iv < k' := by omega
        change (axMap Sigs.Prefix.refl (collapseTerm P fe) (Ctx.proj (Fin.castSucc ⟨iv, hi'⟩) (Δ'.snoc A))).subst _ =
          Ctx.proj (Fin.castSucc ⟨iv, hi'⟩) ((Ctx.substN (collapseSubst P ev m hm) k'
            (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ')).snoc _)
        rw [Ctx.proj_castSucc, Ctx.proj_castSucc]
        exact ih ⟨iv, hi'⟩

private theorem unfoldDefAuxCtx_append_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ a b' c' : Nat}
    (Γ : Ctx (defAuxSigs P b syn) ℓ a b') (Δ : Ctx (defAuxSigs P b syn) ℓ b' c') :
    unfoldDefAuxCtx P b syn bev (Γ ++ Δ) =
      unfoldDefAuxCtx P b syn bev Γ ++ unfoldDefAuxCtx P b syn bev Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ' A ih =>
    change (unfoldDefAuxCtx P b syn bev (Γ ++ Δ')).snoc (unfoldDefAux P b syn bev A) =
      (unfoldDefAuxCtx P b syn bev Γ ++ unfoldDefAuxCtx P b syn bev Δ').snoc (unfoldDefAux P b syn bev A)
    rw [ih]

private theorem primMapCtx_append_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ a b' c' : Nat}
    (Γ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ a b')
    (Δ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ b' c') :
    primMapCtx P b syn bev (Γ ++ Δ) =
      primMapCtx P b syn bev Γ ++ primMapCtx P b syn bev Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ' A ih =>
    change (primMapCtx P b syn bev (Γ ++ Δ')).snoc (primMap P b syn bev A) =
      (primMapCtx P b syn bev Γ ++ primMapCtx P b syn bev Δ').snoc (primMap P b syn bev A)
    rw [ih]

private theorem unfoldDefAux_subst_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ' m n : Nat}
    (σ : Subst (defAuxSigs P b syn) ℓ' m n) (e : Expr (defAuxSigs P b syn) ℓ' m) :
    unfoldDefAux P b syn bev (e.subst σ) =
      (unfoldDefAux P b syn bev e).subst (fun v => unfoldDefAux P b syn bev (σ v)) := by
  have hunf_ren : ∀ {k₁ k₂ : Nat} (r : Ren k₁ k₂) (x : Expr (defAuxSigs P b syn) ℓ' k₁),
      unfoldDefAux P b syn bev (x.rename r) = (unfoldDefAux P b syn bev x).rename r := by
    intro k₁ k₂ r x; induction x generalizing k₂ with
    | var _ | sort _ => rfl
    | const η ls =>
      simp only [Expr.rename, unfoldDefAux]
      cases classifyDefAuxHead syn.registry.length η with
      | inl _ => rfl
      | inr _ =>
        simp only [Expr.wkClosed_eq_rename, Expr.rename_rename]
        congr 1; funext v; exact Fin.elim0 v
    | ind _ _ _ _ _ ihp ihi =>
      simp only [Expr.rename, unfoldDefAux]; congr 1
      · funext q; exact ihp q r
      · funext i; exact ihi i r
    | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
      simp only [Expr.rename, unfoldDefAux]; congr 1
      · funext q; exact ihp q r
      · funext f; exact ihf f r
      · funext rf; exact ihr rf r
    | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihMaj =>
      simp only [Expr.rename, unfoldDefAux]; congr 1
      · funext q; exact ihp q r
      · funext t; exact ihm t r
      · funext t c; exact ihmin t c r
      · funext i; exact ihi i r
      · exact ihMaj r
    | quot _ _ _ _ ih1 ih2 => simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 r]
    | quotMk _ _ _ _ _ ih1 ih2 ih3 => simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 r, ih3 r]
    | quotLift _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 r, ih3 r, ih4 r, ih5 r, ih6 r]
    | quotInd _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 r, ih3 r, ih4 r, ih5 r]
    | app _ _ ih1 ih2 => simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 r]
    | lam _ _ ih1 ih2 => simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 (Ren.lift r)]
    | forallE _ _ ih1 ih2 => simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 (Ren.lift r)]
    | letE _ _ _ ih1 ih2 ih3 => simp only [Expr.rename, unfoldDefAux, ih1 r, ih2 r, ih3 (Ren.lift r)]
  have hlift : ∀ {k₁ k₂ : Nat} (τ : Subst (defAuxSigs P b syn) ℓ' k₁ k₂),
      (fun v : Var (k₁ + 1) => unfoldDefAux P b syn bev (Subst.lift τ v)) =
        Subst.lift (fun v => unfoldDefAux P b syn bev (τ v)) := by
    intro k₁ k₂ τ; funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last, unfoldDefAux]
    | cast w => simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom, hunf_ren]
  induction e generalizing n with
  | var _ | sort _ => rfl
  | const η ls =>
    simp only [Expr.subst, unfoldDefAux]
    cases classifyDefAuxHead syn.registry.length η with
    | inl _ => rfl
    | inr _ => simp only [Expr.wkClosed_subst]
  | ind _ _ _ _ _ ihp ihi =>
    simp only [Expr.subst, unfoldDefAux]; congr 1
    · funext q; exact ihp q σ
    · funext i; exact ihi i σ
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    simp only [Expr.subst, unfoldDefAux]; congr 1
    · funext q; exact ihp q σ
    · funext f; exact ihf f σ
    · funext rf; exact ihr rf σ
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihMaj =>
    simp only [Expr.subst, unfoldDefAux]; congr 1
    · funext q; exact ihp q σ
    · funext t; exact ihm t σ
    · funext t c; exact ihmin t c σ
    · funext i; exact ihi i σ
    · exact ihMaj σ
  | quot _ _ _ _ ih1 ih2 => simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 σ]
  | quotMk _ _ _ _ _ ih1 ih2 ih3 => simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 σ, ih3 σ]
  | quotLift _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 σ, ih3 σ, ih4 σ, ih5 σ, ih6 σ]
  | quotInd _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 σ, ih3 σ, ih4 σ, ih5 σ]
  | app _ _ ih1 ih2 => simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 σ]
  | lam _ _ ih1 ih2 => simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 (Subst.lift σ), hlift]
  | forallE _ _ ih1 ih2 => simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 (Subst.lift σ), hlift]
  | letE _ _ _ ih1 ih2 ih3 => simp only [Expr.subst, unfoldDefAux, ih1 σ, ih2 σ, ih3 (Subst.lift σ), hlift]

private theorem primMap_unfoldDefAux_subst_base_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ m n : Nat}
    (e : Expr P.ζ ℓ m) (σ : Subst (defAuxSigs P b syn) ℓ m n) :
    primMap P b syn bev (unfoldDefAux P b syn bev ((e.map (baseToDefAux P b syn bev).sigs).subst σ)) =
      (e.map (.step .refl)).subst (fun v => primMap P b syn bev (unfoldDefAux P b syn bev (σ v))) := by
  rw [unfoldDefAux_subst_cv]
  unfold primMap
  rw [← axMap_subst]
  change (primMap P b syn bev (unfoldDefAux P b syn bev (e.map (baseToDefAux P b syn bev).sigs))).subst _ = _
  rw [primMap_unfoldDefAux_base_cv]

private theorem ordIdsBefore_sublist_take_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (j : Fin (b.types.length + syn.registry.length))
    (c : Fin (ctorsOfT syn.outss j.val)) (m : Nat) :
    List.Sublist (ordIdsBefore bev j c m) (((syn.fields j c).take m).map Prod.fst) := by
  unfold ordIdsBefore
  have h1 : (bev.ctor j c).ordBefore m =
      ((List.finRange (bev.ctor j c).nf).take m).filter (fun g => !(bev.ctor j c).isRec g) := by
    unfold CtorEv.ordBefore
    have htake : (List.finRange (bev.ctor j c).nf).filter (fun g => decide (g.val < m)) =
        (List.finRange (bev.ctor j c).nf).take m := by
      generalize (bev.ctor j c).nf = n
      induction n with
      | zero => simp
      | succ n' ih =>
        rw [List.finRange_succ_last, List.filter_append]
        have hmap : List.filter (fun g : Fin (n' + 1) => decide (g.val < m)) ((List.finRange n').map Fin.castSucc) =
            ((List.finRange n').filter (fun g => decide (g.val < m))).map Fin.castSucc := by
          rw [List.filter_map]; rfl
        rw [hmap, ih]
        by_cases h : n' < m
        · simp only [Fin.val_last, h, decide_true, List.filter_cons_of_pos, List.filter_nil,
            List.take_append, List.length_map, List.length_finRange,
            List.take_of_length_le (by simp; omega : ((List.finRange n').map Fin.castSucc).length ≤ m), List.map_take]
          cases hd : m - n' with
          | zero => omega
          | succ k => simp
        · simp only [Fin.val_last, h, decide_false, Bool.false_eq_true, not_false_eq_true,
            List.filter_cons_of_neg, List.filter_nil, List.append_nil,
            List.take_append_of_le_length (by simp; omega : m ≤ ((List.finRange n').map Fin.castSucc).length),
            List.map_take]
    rw [← List.filter_filter]
    have hcomm : ∀ {α : Type} (p q : α → Bool) (l : List α),
        (l.filter p).filter q = (l.filter q).filter p := by
      intro α p q l; induction l with
      | nil => rfl
      | cons x xs ih => cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]
    rw [hcomm, htake]
  have hsub1 : List.Sublist ((bev.ctor j c).ordBefore m) ((List.finRange (bev.ctor j c).nf).take m) := by
    rw [h1]; exact List.filter_sublist
  have hsub2 := hsub1.map (fun g : Fin (bev.ctor j c).nf =>
    ((syn.fields j c)[g.val]'(by rw [← bev.dims_ctor]; exact g.isLt)).1)
  have hmap_eq : (((List.finRange (bev.ctor j c).nf).take m).map fun g : Fin (bev.ctor j c).nf =>
      ((syn.fields j c)[g.val]'(by rw [← bev.dims_ctor]; exact g.isLt)).1) =
      ((syn.fields j c).take m).map Prod.fst := by
    apply List.ext_getElem
    · simp [bev.dims_ctor]
    · intro k h1 h2; simp
  rwa [hmap_eq] at hsub2

private theorem avoidsPriv_apps_iff_cv {priv : Nat → Name} :
    ∀ {f : OpenTerm} {xs : List OpenTerm},
      (f.apps xs).AvoidsPriv priv ↔ f.AvoidsPriv priv ∧ ∀ x ∈ xs, x.AvoidsPriv priv := by
  intro f xs; induction xs generalizing f with
  | nil => simp [OpenTermH.apps]
  | cons x rest ih =>
    change (OpenTermH.apps (.app f x) rest).AvoidsPriv priv ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨hf, hx⟩, hrest⟩
      refine ⟨hf, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hrest y hy'
    · rintro ⟨hf, hall⟩
      exact ⟨⟨hf, hall x (List.mem_cons_self ..)⟩, fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩

set_option maxHeartbeats 800000 in -- reason: builds positive child field witness by combining collapse, canonical-walk comparison, and extTerm β-reduction
/-- Positive child ordinary field witness (`ctor-valid.md` §2.3). -/
theorem aux_ordChild {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (his : auxIsChild P b syn bev a c f = true) :
    let j := Fin.natAdd b.types.length a
    let c_aux := c.cast (bev.dims_aux_ctors a)
    ∃ pf : NestedPosField (E₀ := P.E) (I := blockOf P b syn bev)
        (nestedStates P b syn bev) (nestedStates P b syn bev a) c
        (auxIsChild P b syn bev a c) f,
      (∀ (s' : Fin b.types.length) idx,
        syn.exits j c_aux (wr bev a c f) = .recursive (.inl s') idx →
        pf.target = .inl s') ∧
      (∀ (a' : Fin syn.registry.length) idx,
        syn.exits j c_aux (wr bev a c f) = .recursive (.inr a') idx →
        pf.target = .inr a') := by
  intro j c_aux
  let e := bev.entry a
  let I := blockOf P b syn bev
  let ι := blockSig P b syn bev
  let st := nestedStates P b syn bev a
  let g := wr bev a c f
  let g_ev := evPos bev a c f
  let ev := bev.ctor j c_aux
  let fields_b := syn.fields j c_aux
  let args_b := syn.args j c_aux g
  let tail_b := syn.tails j c_aux g
  let Γ_def := defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)
  let ι_ren := ordToDefAuxRen hlay bev hprov a c f.val (Nat.le_of_lt f.isLt)
  let ordIds := syn.P.map Prod.fst ++ ordIdsOfEntry bev a c f.val (Nat.le_of_lt f.isLt)
  have hE_def : EnvWF (defAuxEnv P b syn bev) := defAuxEnv_envWF (bev := bev) hlay
  have hdefs_def := defAuxEnv_defRowsRead (bev := bev)
  have hgB : GadgetsOK P.rows syn.unaryGadgets syn.binaryGadgets :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΓ_def_wf : (defAuxEnv P b syn bev)[Γ_def] ⊢ ok :=
    defAuxOrdCtx_wf (bev := bev) a c f.val (Nat.le_of_lt f.isLt)
  have hι_wf := ordCtx_ren_wf hlay bev hprov a c f.val (Nat.le_of_lt f.isLt)
  have hnp : syn.P.length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq; omega
  -- 1. Unpack `.recursive tgt_syn idx_b` and `ev.exit g_ev = .recursive arity Δ_ev t' κ ...`
  have hex_rec : ∃ tgt_syn idx_b, syn.exits j c_aux g = .recursive tgt_syn idx_b := by
    unfold auxIsChild at his
    cases hx : syn.exits j c_aux g with
    | ordinary => rw [hx] at his; simp at his
    | recursive t idx => exact ⟨t, idx, rfl⟩
  obtain ⟨tgt_syn, idx_b, hsynRec⟩ := hex_rec
  have hev_rec : ∃ arity Δ_ev t' κ hΔ_wf hconv_ev,
      ev.exit g_ev = .recursive arity Δ_ev t' κ hΔ_wf hconv_ev := by
    have hE := bev.reads.2.2.1 j c_aux g
    dsimp only at hE
    rw [hsynRec] at hE
    cases hx : (bev.ctor j c_aux).exit ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ with
    | ordinary _ _ => rw [hx] at hE; exact hE.elim
    | recursive ar Δ t' κ hΔ hc => exact ⟨ar, Δ, t', κ, hΔ, hc, hx⟩
  obtain ⟨arity, Δ_ev, t', κ, hΔ_wf, hconv_ev, hev_ex⟩ := hev_rec
  have hER : args_b.length = arity ∧
      (let t := tgt_syn; match t with | .inl s' => s'.val | .inr k' => b.types.length + k'.val) = t'.val ∧
      (∀ (i : Fin arity) (hi : i.val < args_b.length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g_ev.val g_ev.isLt.le ++ teleTake Δ_ev i.val i.isLt.le))
          (localMapT (syn.P.map Prod.fst ++ (fields_b.take g_ev.val).map Prod.fst ++
            (args_b.take i.val).map Prod.fst) (bev.fe.np + g_ev.val + i.val))
          (OpenTerm.close bev.priv (args_b[i.val]'hi).2) (teleAt Δ_ev i)) ∧
      (∀ (i : Fin (bev.fe.nidx t')) (hi : i.val < idx_b.length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g_ev.val g_ev.isLt.le ++ Δ_ev))
          (localMapT (syn.P.map Prod.fst ++ (fields_b.take g_ev.val).map Prod.fst ++
            args_b.map Prod.fst) (bev.fe.np + g_ev.val + arity))
          (OpenTerm.close bev.priv (idx_b[i.val]'hi)) (κ i)) := by
    have hE := bev.reads.2.2.1 j c_aux g
    dsimp only at hE
    rw [hsynRec] at hE
    have hev_ex' : (bev.ctor j c_aux).exit ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ =
        .recursive arity Δ_ev t' κ hΔ_wf hconv_ev := hev_ex
    rw [hev_ex'] at hE
    exact ⟨hE.1, hE.2.1, fun i hi => (hE.2.2.1 i hi).1, fun i hi => (hE.2.2.2 i hi).1⟩
  obtain ⟨hargs_len, htgt_val, hargs_rd, hidx_rd⟩ := hER
  have htoSort : toSortIdx b.types.length syn.registry.length t' = tgt_syn := by
    cases tgt_syn with
    | inl s' =>
      have ht' : t' = Fin.castAdd syn.registry.length s' := Fin.ext htgt_val.symm
      rw [ht', toSortIdx_castAdd]
    | inr k' =>
      have ht' : t' = Fin.natAdd b.types.length k' := Fin.ext htgt_val.symm
      rw [ht', toSortIdx_natAdd]
  -- 2. Collapse `Δ_ev` and `κ` into `P.E[ordCtx P ev g_ev.val _]`, then rename into `defAuxOrdCtx`
  let Δ_col_raw := collapseTele P ev g_ev.val g_ev.isLt.le Δ_ev
  have hΔ_col_raw_wf : TeleWF P.E (fun _ => True) (ordCtx P ev g_ev.val g_ev.isLt.le) Δ_col_raw :=
    collapse_teleWF P ev g_ev.val g_ev.isLt.le hΔ_wf
  let hcut_len : bev.fe.np + (ev.ordBefore g_ev.val).length =
      bev.fe.np + (ev.ordBefore (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length :=
    congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c f).symm
  let Δ_col : Ctx P.ζ syn.universes.length
      (bev.fe.np + (ev.ordBefore (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length)
      (bev.fe.np + (ev.ordBefore (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length + arity) :=
    Ctx.renameN (Fin.cast hcut_len) Δ_col_raw
  have hΔ_col_wf : TeleWF P.E (fun _ => True)
      (ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt)) (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)))
      Δ_col := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ ≤ ev.nf) (h2 : m₂ ≤ ev.nf)
        (Δ : Ctx P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length)
          (bev.fe.np + (ev.ordBefore m₁).length + arity)),
        TeleWF P.E (fun _ => True) (ordCtx P ev m₁ h1) Δ →
        TeleWF P.E (fun _ => True) (ordCtx P ev m₂ h2)
          (Ctx.renameN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) Δ) := by
      intro m₁ m₂ hm h1 h2 Δ hwf; subst hm
      rw [ctx_renameN_id_cv rfl]; exact hwf
    exact hgo (ordCut_eq_evPos_cv bev a c f).symm g_ev.isLt.le
      (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) Δ_col_raw hΔ_col_raw_wf
  let tele : Ctx P.ζ syn.universes.length (bev.fe.np + f.val) (bev.fe.np + f.val + arity) :=
    Ctx.renameN ι_ren Δ_col
  let Δ_b : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) (bev.fe.np + f.val + arity) :=
    tele.map (baseToDefAux P b syn bev).sigs
  have hΔ_b_eq : Δ_b = Ctx.renameN ι_ren (Δ_col.map (baseToDefAux P b syn bev).sigs) :=
    ctx_renameN_map_cv (baseToDefAux P b syn bev).sigs ι_ren Δ_col
  have ⟨hΓ_b, hι_lift⟩ :
      ((defAuxEnv P b syn bev)[Γ_def ++ Δ_b] ⊢ ok) ∧
      ((defAuxEnv P b syn bev)[Γ_def ++ Δ_b] ⊢ (fun v => .var (ι_ren.liftN arity v)) ⊣
        (ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
          (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt))).map (baseToDefAux P b syn bev).sigs ++
        Δ_col.map (baseToDefAux P b syn bev).sigs) := by
    rw [hΔ_b_eq]
    exact ctx_renameN_wf_cv hΓ_def_wf hι_wf (hΔ_col_wf.map (baseToDefAux P b syn bev))
  -- Collapse `κ` and extract `SubstWF` for `Fin.append pVars idx_def`
  let κ_col_raw : Fin (bev.fe.nidx t') →
      Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore g_ev.val).length + arity) :=
    fun i => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (κ i)).subst
      ((collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity)
  let κ_col : Fin (bev.fe.nidx t') →
      Expr P.ζ syn.universes.length
        (bev.fe.np + (ev.ordBefore (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length + arity) :=
    fun i => (κ_col_raw i).rename (Ren.liftN (Fin.cast hcut_len) arity)
  have hnidx_eq : NestedTarget.nindices (nestedStates P b syn bev) tgt_syn = bev.fe.nidx t' := by
    rw [← htoSort]
    cases t' using Fin.addCases with
    | left s' =>
      rw [toSortIdx_castAdd]; rfl
    | right k' =>
      rw [toSortIdx_natAdd]
      exact (bev.entry k').nidx_eq
  let indices₀ : Fin (NestedTarget.nindices (nestedStates P b syn bev) tgt_syn) →
      Expr P.ζ syn.universes.length (bev.fe.np + f.val + arity) :=
    fun i => (κ_col (i.cast hnidx_eq)).rename (ι_ren.liftN arity)
  let idx_def : Fin (bev.fe.nidx t') →
      Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity) :=
    fun i => ((κ_col i).rename (ι_ren.liftN arity)).map (baseToDefAux P b syn bev).sigs
  let pVars_b : Fin bev.fe.np → Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity) :=
    fun q => .var ⟨q.val, by omega⟩
  -- `SubstWF` for `Fin.append pVars κ_col_raw` in `P.E[ordCtx g_ev ++ Δ_col_raw]`
  have hSub_col_raw : P.E[ordCtx P ev g_ev.val g_ev.isLt.le ++ Δ_col_raw] ⊢
      Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _)) κ_col_raw ⊣
      (bev.fe.params ++ bev.fe.indices t') := by
    have hΓev_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g_ev.val g_ev.isLt.le ++ Δ_ev] ⊢ ok :=
      bev.fe.exp_to_tele_ctxWF (hΔ_wf.appendCtxWF (ev.ctxWF_prefix g_ev.val g_ev.isLt.le))
    have hpi_ty : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g_ev.val g_ev.isLt.le] ⊢
        Δ_ev.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t').apps
          (Fin.append (paramVars bev.fe.np (by omega)) κ)) : .sort (ev.u g_ev) :=
      bev.fe.exp_to_tele hconv_ev.right
    obtain ⟨uBody, hBody⟩ := pi_body_sort hpi_ty
    obtain ⟨hArgs_exp, _⟩ := famAx_apps_inv P.wf bev.fe hΓev_wf t' (paramVars bev.fe.np (by omega)) κ hBody
    have hΔ_ax : TeleWF P.E (fun _ => True)
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
          (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g_ev.val g_ev.isLt.le))
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ_ev) :=
      axInst_teleWF (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele_teleWF hΔ_wf)
    have hsub_lift : P.E[ordCtx P ev g_ev.val g_ev.isLt.le ++ Δ_col_raw] ⊢
        (collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity ⊣
        axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
          (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g_ev.val g_ev.isLt.le ++ Δ_ev) := by
      have h1 := SubstEqR.liftN hΔ_ax (collapseSubst_wf P ev g_ev.val g_ev.isLt.le).2
      rwa [axMapCtx_append]
    intro w
    have hw := (axInst_sound (formerCollapseInst P bev.fe) (hArgs_exp w)).substitution hsub_lift
    have hctx_get : axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((bev.fe.params ++ bev.fe.indices t').map
          (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w) =
        (bev.fe.params ++ bev.fe.indices t').get w := by
      rw [Ctx.get_map, axMap_of_prefix]
      exact (Expr.functor syn.universes.length _).map_id_apply P.ζ _
    have hfun_eq : Subst.comp
        (fun v => axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Fin.append (paramVars bev.fe.np (by omega)) κ v))
        ((collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity) =
      Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _)) κ_col_raw := by
      funext u
      cases u using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Fin.append_left, paramVars, axMap, Expr.subst]
        have hlt : q.val < bev.fe.np + g_ev.val := by omega
        have hlift_q : (collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity ⟨q.val, by omega⟩ =
            ((collapseSubst P ev g_ev.val g_ev.isLt.le) ⟨q.val, hlt⟩).wkN arity := by
          have hgo : ∀ (d : Nat) (x : Var (bev.fe.np + g_ev.val)),
              (collapseSubst P ev g_ev.val g_ev.isLt.le).liftN d ⟨x.val, by omega⟩ =
                ((collapseSubst P ev g_ev.val g_ev.isLt.le) x).wkN d := by
            intro d; induction d with
            | zero => intro x; simp [Subst.liftN, Expr.wkN]
            | succ d' ih =>
              intro x
              change Subst.lift ((collapseSubst P ev g_ev.val g_ev.isLt.le).liftN d')
                (Fin.castSucc ⟨x.val, by omega⟩) = _
              rw [Subst.lift_castSucc, ih x]
              rfl
          exact hgo arity ⟨q.val, hlt⟩
        change (collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity ⟨q.val, by omega⟩ = _
        rw [hlift_q, collapseSubst_param P ev g_ev.val g_ev.isLt.le q]
        have hwk_var : ∀ (d : Nat), (Expr.var (ζ := P.ζ) (ℓ := syn.universes.length)
            ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore g_ev.val).length)).wkN d =
            .var ⟨q.val, by omega⟩ := by
          intro d; induction d with
          | zero => rfl
          | succ d' ih =>
            rw [Expr.wkN, ih]
            simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom,
              show q.val < bev.fe.np + (ev.ordBefore g_ev.val).length + d' by omega]
        exact hwk_var arity
      | right i =>
        simp only [Subst.comp, Fin.append_right, κ_col_raw]
    change P.E[ordCtx P ev g_ev.val g_ev.isLt.le ++ Δ_col_raw] ⊢
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (by omega)) κ w)).subst
        ((collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity) :
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        ((((bev.fe.params ++ bev.fe.indices t').map
          (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
          (Fin.append (paramVars bev.fe.np (by omega)) κ))).subst
        ((collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity) at hw
    rw [← axMap_subst, hctx_get, Expr.subst_subst] at hw
    have hfun_w : (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (by omega)) κ w)).subst
        ((collapseSubst P ev g_ev.val g_ev.isLt.le).liftN arity) =
      Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _)) κ_col_raw w :=
      congrFun hfun_eq w
    rwa [hfun_eq, hfun_w] at hw
  -- Transport `hSub_col_raw` across `hcut_len`, `baseToDefAux`, and `ι_ren.liftN arity` into `defAuxEnv[Γ_def ++ Δ_b]`
  have hSub_col : P.E[ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
      (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) ++ Δ_col] ⊢
      Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _)) κ_col ⊣
      (bev.fe.params ++ bev.fe.indices t') := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ ≤ ev.nf) (h2 : m₂ ≤ ev.nf)
        (Δ : Ctx P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length)
          (bev.fe.np + (ev.ordBefore m₁).length + arity))
        (κ' : Fin (bev.fe.nidx t') → Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length + arity)),
        (P.E[ordCtx P ev m₁ h1 ++ Δ] ⊢
          Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _)) κ' ⊣
          (bev.fe.params ++ bev.fe.indices t')) →
        (P.E[ordCtx P ev m₂ h2 ++
          Ctx.renameN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) Δ] ⊢
          Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _))
            (fun i => (κ' i).rename (Ren.liftN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) arity)) ⊣
          (bev.fe.params ++ bev.fe.indices t')) := by
      intro m₁ m₂ hm h1 h2 Δ κ' hS; subst hm
      rw [ctx_renameN_id_cv rfl]
      simpa only [ren_liftN_id_cv rfl arity, Expr.rename_id] using hS
    exact hgo (ordCut_eq_evPos_cv bev a c f).symm g_ev.isLt.le
      (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) Δ_col_raw κ_col_raw hSub_col_raw
  have hSub_def : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b] ⊢
      Fin.append pVars_b idx_def ⊣ (bev.fe.params ++ bev.fe.indices t').map (baseToDefAux P b syn bev).sigs := by
    have hSub_col_map : (defAuxEnv P b syn bev)[(ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
        (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) ++ Δ_col).map (baseToDefAux P b syn bev).sigs] ⊢
        (fun w => (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _))
          κ_col w).map (baseToDefAux P b syn bev).sigs) ⊣
        (bev.fe.params ++ bev.fe.indices t').map (baseToDefAux P b syn bev).sigs := fun w => by
      have hw := Defeq.map (baseToDefAux P b syn bev) (hSub_col w)
      rwa [Expr.map_subst, ← Ctx.get_map] at hw
    have hmap_app : ((ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
        (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) ++ Δ_col).map (baseToDefAux P b syn bev).sigs) =
        (ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
          (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt))).map (baseToDefAux P b syn bev).sigs ++
        Δ_col.map (baseToDefAux P b syn bev).sigs := Ctx.map_append _ _ _
    rw [hmap_app] at hSub_col_map
    have h1 := SubstWF.comp hSub_col_map hι_lift
    have hfun : Subst.comp
        (fun w => (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _))
          κ_col w).map (baseToDefAux P b syn bev).sigs)
        (fun v => (.var (ι_ren.liftN arity v) : Expr (defAuxSigs P b syn) syn.universes.length _)) =
        Fin.append pVars_b idx_def := by
      funext w
      cases w using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Fin.append_left, Expr.map, Expr.subst, pVars_b]
        apply congrArg Expr.var
        have hgo : ∀ (d : Nat) (x : Var (bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (Fin.cast (bev.dims_aux_ctors a) c)).ordBefore
            (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length)),
            (ι_ren.liftN d ⟨x.val, by omega⟩).val = (ι_ren x).val := by
          intro d; induction d with
          | zero => intro x; rfl
          | succ d' ih =>
            intro x
            change (Ren.lift (ι_ren.liftN d') (Fin.castSucc ⟨x.val, by omega⟩)).val = _
            have hlt_x : x.val < bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (Fin.cast (bev.dims_aux_ctors a) c)).ordBefore
                (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length + d' := by omega
            simp only [Ren.lift, Fin.val_castSucc, hlt_x, ↓reduceDIte]
            exact ih x
        apply Fin.ext
        rw [hgo arity ⟨q.val, by omega⟩]
        unfold ι_ren ordToDefAuxRen
        simp [q.isLt]
      | right i =>
        simp only [Subst.comp, Fin.append_right, idx_def]
        rw [expr_subst_var_eq_rename_cv, ← Expr.map_rename]
    rwa [hfun] at h1
  -- 3. Build `e_tail_bc` and prove its typing and `Reads` in `defAuxEnv[Γ_def ++ Δ_b]`
  let e_hd : Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity) :=
    match toSortIdx b.types.length syn.registry.length t' with
    | .inl s' => .const ((famAxHeadOf P.ζ syn.universes.length b.types.length s').map
        (pubToDefAux P b syn bev).sigs) Level.param
    | .inr k' => .const (defAuxHead P b syn k') Level.param
  let e_tail_bc : Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity) :=
    e_hd.apps (Fin.append pVars_b idx_def)
  have hhd_ty : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b] ⊢ e_hd :
      (((bev.fe.params ++ bev.fe.indices t').map (baseToDefAux P b syn bev).sigs).pi (.sort bev.fe.level)).wkClosed := by
    cases t' using Fin.addCases with
    | left s' =>
      have hts := toSortIdx_castAdd b.types.length syn.registry.length s'
      dsimp only [e_hd]; rw [hts]; dsimp only
      have hconst_pub : bev.fe.pubEnv[.nil] ⊢
          .const (famAxHeadOf P.ζ syn.universes.length b.types.length s') Level.param :
          (bev.fe.A (Fin.castAdd syn.registry.length s')).map
            (famAxPrefix P.ζ syn.universes.length b.types.length) := by
        have hget : (bev.fe.pubEnv.get (famAxHeadOf P.ζ syn.universes.length b.types.length s')).constType =
            (bev.fe.A (Fin.castAdd syn.registry.length s')).map
              (famAxPrefix P.ζ syn.universes.length b.types.length) := by
          unfold FormerEv.pubEnv
          exact axEnvAux_get_fam P.E (fun s0 : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s0))
            b.types.length (Nat.le_refl _) s'
        have htyA : bev.fe.pubEnv[.nil] ⊢
            Expr.wkClosed ((bev.fe.pubEnv.get (famAxHeadOf P.ζ syn.universes.length b.types.length s')).constType{(Level.param : Param syn.universes.length → Level syn.universes.length)}) :
            .sort (bev.fe.uA (Fin.castAdd syn.registry.length s')) := by
          have h1 := (bev.fe.A_conv (Fin.castAdd syn.registry.length s')).left.map
            (axEnvPrefix P.E (fun s0 : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s0))
              b.types.length (Nat.le_refl _))
          rw [axEnvPrefix_sigs] at h1
          have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
          simpa [hget, Expr.instL_param, Expr.wkClosed_eq_rename, hid, Expr.rename_id] using h1
        have hc := DefeqR.constDF (E := bev.fe.pubEnv) (K := .all) (Γ := .nil)
          (η := famAxHeadOf P.ζ syn.universes.length b.types.length s') (ls := Level.param) htyA
        have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
        simpa [hget, Expr.instL_param, Expr.wkClosed_eq_rename, hid, Expr.rename_id] using hc
      have hconvA : bev.fe.pubEnv[.nil] ⊢
          (bev.fe.A (Fin.castAdd syn.registry.length s')).map (famAxPrefix P.ζ syn.universes.length b.types.length) ≡
          (bev.fe.teleTypes (Fin.castAdd syn.registry.length s')).map (famAxPrefix P.ζ syn.universes.length b.types.length) :
          .sort (bev.fe.uA (Fin.castAdd syn.registry.length s')) := by
        have h1 := (bev.fe.A_conv (Fin.castAdd syn.registry.length s')).map
          (axEnvPrefix P.E (fun s0 : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s0))
            b.types.length (Nat.le_refl _))
        rwa [axEnvPrefix_sigs] at h1
      have hty_nil := (Defeq.defeqDF hconvA hconst_pub).map (pubToDefAux P b syn bev)
      have hpre : (baseToDefAux P b syn bev).sigs =
          (famAxPrefix P.ζ syn.universes.length b.types.length).trans (pubToDefAux P b syn bev).sigs :=
        sigsPrefix_eq _ _
      have hty_tele : (defAuxEnv P b syn bev)[.nil] ⊢
          .const ((famAxHeadOf P.ζ syn.universes.length b.types.length s').map (pubToDefAux P b syn bev).sigs) Level.param :
          ((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s')).map
            (baseToDefAux P b syn bev).sigs).pi (.sort bev.fe.level) := by
        have hmp : ((bev.fe.teleTypes (Fin.castAdd syn.registry.length s')).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)).map (pubToDefAux P b syn bev).sigs =
            ((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s')).map
              (baseToDefAux P b syn bev).sigs).pi (.sort bev.fe.level) := by
          have hcomp : ((bev.fe.teleTypes (Fin.castAdd syn.registry.length s')).map
              (famAxPrefix P.ζ syn.universes.length b.types.length)).map (pubToDefAux P b syn bev).sigs =
              (bev.fe.teleTypes (Fin.castAdd syn.registry.length s')).map
                ((famAxPrefix P.ζ syn.universes.length b.types.length).trans (pubToDefAux P b syn bev).sigs) :=
            ((Expr.functor syn.universes.length _).map_comp_apply _ _ _).symm
          rw [hcomp, ← hpre]
          unfold FormerEv.teleTypes
          rw [Ctx.map_pi]; rfl
        rwa [hmp] at hty_nil
      have hwk : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b] ⊢
          (Expr.const ((famAxHeadOf P.ζ syn.universes.length b.types.length s').map (pubToDefAux P b syn bev).sigs) Level.param).wkClosed :
          (((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s')).map
            (baseToDefAux P b syn bev).sigs).pi (.sort bev.fe.level)).wkClosed :=
        hty_tele.wkClosed
      simpa only [Expr.wkClosed_eq_rename, Expr.rename] using hwk
    | right k' =>
      have hts := toSortIdx_natAdd b.types.length syn.registry.length k'
      dsimp only [e_hd]; rw [hts]; dsimp only
      have htyAux : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b] ⊢
          Expr.wkClosed (((defAuxEnv P b syn bev).get (defAuxHead P b syn k')).constType{(Level.param : Param syn.universes.length → Level syn.universes.length)}) :
          .sort (bev.fe.uA (Fin.natAdd b.types.length k')) := by
        rw [defAuxEnv_get_aux_cv bev k', Expr.instL_param]
        have h1 := (bev.fe.A_conv (Fin.natAdd b.types.length k')).right.map (baseToDefAux P b syn bev)
        simpa only [FormerEv.teleTypes, Expr.map, Expr.wkClosed_eq_rename, Expr.rename] using h1.wkClosed (Γ := Γ_def ++ Δ_b)
      have hc := DefeqR.constDF (E := defAuxEnv P b syn bev) (K := .all) (Γ := Γ_def ++ Δ_b)
        (η := defAuxHead P b syn k') (ls := Level.param) htyAux
      rw [defAuxEnv_get_aux_cv bev k', Expr.instL_param] at hc
      unfold FormerEv.teleTypes at hc
      rw [Ctx.map_pi] at hc
      exact hc
  have hty_bc : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b] ⊢ e_tail_bc : .sort bev.fe.level := by
    have happs := defeq_apps_pi_cv hhd_ty hSub_def
    simpa only [Expr.subst, e_tail_bc] using happs
  have ⟨u_pi, hty_pi⟩ := ctx_pi_sort_cv hΓ_b hty_bc
  -- 4. Build `Reads` of `OpenTerm.close bev.priv (bindRaw false args_b tail_b)` as `Ctx.pi e_tail_bc Δ_b`
  have hopenB := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c_aux
  have hwalkB := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c_aux g
  have hwalkRec := hwalkB.2.1
  rw [hsynRec] at hwalkRec
  obtain ⟨hd_b, hmemHd_b, hsp_tailB, hidxB_len, hidxB_clean⟩ := hwalkRec
  have hargs_clean := fieldWalkT_clean_cv hwalkB.1
  have havPrivB := syn_ctor_avoidsPriv P b syn bev hlay j c_aux
  have hdomB_cl : (fields_b[g]).2.ClosedAt 0 := hopenB.2.2.2.2.2.2.1 _ (List.getElem_mem g.isLt)
  obtain ⟨bs_b, tail_b_c, hcw_b, hbs_b_lvl, htail_b_lvl⟩ :=
    fieldWalkT_to_canonWalk hwalkB.1 (openTermH_lvlMapEq_refl _)
  have ⟨hbs_b_cl, htail_bc_cl⟩ := canonWalk_closedAt_cv pred_defRows_closedAt_cv hcw_b hdomB_cl
  have hargs_b_cl : ∀ p ∈ args_b, p.2.ClosedAt 0 := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hlen : bs_b.length = args_b.length := hbs_b_lvl.length_eq
    have hk' : k < bs_b.length := by omega
    have hlvl := ((List.forall₂_iff_get.mp hbs_b_lvl).2 k hk' hk).2
    exact openTerm_lvlMapEq_closedAt_cv hlvl (hbs_b_cl _ (List.getElem_mem hk'))
  have htail_b_cl : tail_b.ClosedAt 0 := openTerm_lvlMapEq_closedAt_cv htail_b_lvl htail_bc_cl
  have hnd_args_b : (syn.P.map Prod.fst ++ (fields_b.take g_ev.val).map Prod.fst ++ args_b.map Prod.fst).Nodup :=
    hwalkB.2.2.1
  have hnd_ord_argsB : (ordIds ++ args_b.map Prod.fst).Nodup := by
    have hnd_ord : ordIds.Nodup := ordIdsOfEntry_sublist_take hlay bev hprov a c f.val (Nat.le_of_lt f.isLt)
    rw [List.nodup_append]
    refine ⟨hnd_ord, (List.nodup_append.mp hnd_args_b).2.1, fun x hx1 y hy2 => ?_⟩
    apply (List.nodup_append.mp hnd_args_b).2.2 x _ y hy2
    rcases List.mem_append.mp hx1 with hP | hOrd
    · exact List.mem_append_left _ hP
    · apply List.mem_append_right
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hOrd
      have hi_f : i < f.val := by simp only [ordIdsOfEntry, List.length_map, List.length_finRange] at hi; exact hi
      obtain ⟨inst⟩ := hprov e.η (auxEntry_not_seed P b syn bev a)
      have hmono := inst.perm_ord_mono (bev.entryDecor_eq a) e.sort c ⟨i, Nat.lt_trans hi_f f.isLt⟩ f hi_f
      simp only [ordIdsOfEntry, List.getElem_map, List.getElem_finRange]
      have hlt_take : (wr bev a c ⟨i, Nat.lt_trans hi_f f.isLt⟩).val < (fields_b.take g_ev.val).length := by
        have hfl : fields_b.length = ev.nf := (bev.dims_ctor j c_aux).symm
        have hgle : g_ev.val ≤ fields_b.length := by
          have hg := g_ev.isLt; dsimp only [ev, j, c_aux] at hfl; omega
        rw [List.length_take, Nat.min_eq_left hgle]; exact hmono
      exact List.mem_map.mpr ⟨_, List.getElem_mem hlt_take, by simp [fields_b, g_ev, j, c_aux]⟩
  have hordIds_len : ordIds.length = bev.fe.np + f.val := by
    simp only [ordIds, List.length_append, List.length_map, ordIdsOfEntry_length, hnp]
  -- Helper: rename a `Reads` from `ordCtx g_ev ++ Δ_col_raw.take d` into `defAuxEnv[Γ_def ++ Δ_b.take d]`
  have hren_ord_to_def : ∀ (d : Nat) (hd : d ≤ arity) (extra : List Nat) (hex : extra.length = d)
      (hnd_ex : (ordIds ++ extra).Nodup)
      (hnd_src_ex : (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c f.val (Nat.le_of_lt f.isLt)) ++ extra).Nodup)
      (t : OpenTerm) (ht_cl : t.ClosedAt 0)
      (x T : Expr P.ζ syn.universes.length
        (bev.fe.np + (ev.ordBefore g_ev.val).length + d)),
      Reads P.E .all P.ρ syn.universes bev.universes_nodup
        (.ofCtx (ordCtx P ev g_ev.val g_ev.isLt.le ++ Δ_col_raw.take d hd))
        (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux g_ev.val ++ extra)
          (bev.fe.np + (ev.ordBefore g_ev.val).length + d))
        (OpenTerm.close bev.priv t) x →
      (P.E[ordCtx P ev g_ev.val g_ev.isLt.le ++ Δ_col_raw.take d hd] ⊢ x : T) →
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (.ofCtx (Γ_def ++ Δ_b.take d hd))
        (localMapT (ordIds ++ extra) (bev.fe.np + f.val + d))
        (OpenTerm.close bev.priv t)
        (((x.rename (Ren.liftN (Fin.cast hcut_len) d)).rename (ι_ren.liftN d)).map (baseToDefAux P b syn bev).sigs) := by
    intro d hd extra hex hnd_ex hnd_src_ex t ht_cl x T hr hty_x
    have htr_cut : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ ≤ ev.nf) (h2 : m₂ ≤ ev.nf)
        (Δ : Ctx P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length)
          (bev.fe.np + (ev.ordBefore m₁).length + arity))
        (y Ty : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length + d)),
        Reads P.E .all P.ρ syn.universes bev.universes_nodup
          (.ofCtx (ordCtx P ev m₁ h1 ++ Δ.take d hd))
          (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux m₁ ++ extra)
            (bev.fe.np + (ev.ordBefore m₁).length + d))
          (OpenTerm.close bev.priv t) y →
        (P.E[ordCtx P ev m₁ h1 ++ Δ.take d hd] ⊢ y : Ty) →
        Reads P.E .all P.ρ syn.universes bev.universes_nodup
          (.ofCtx (ordCtx P ev m₂ h2 ++
            (Ctx.renameN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) Δ).take d hd))
          (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux m₂ ++ extra)
            (bev.fe.np + (ev.ordBefore m₂).length + d))
          (OpenTerm.close bev.priv t)
          (y.rename (Ren.liftN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) d)) ∧
        (P.E[ordCtx P ev m₂ h2 ++
            (Ctx.renameN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) Δ).take d hd] ⊢
          y.rename (Ren.liftN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) d) :
          Ty.rename (Ren.liftN (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm)) d)) := by
      intro m₁ m₂ hm h1 h2 Δ y Ty hr0 hty0; subst hm
      rw [ctx_renameN_id_cv rfl, ren_liftN_id_cv rfl d, Expr.rename_id, Expr.rename_id]; exact ⟨hr0, hty0⟩
    obtain ⟨hr1, hty1⟩ := htr_cut (ordCut_eq_evPos_cv bev a c f).symm g_ev.isLt.le
      (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) Δ_col_raw x T hr hty_x
    have hr2 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (.ofCtx ((ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
          (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) ++ Δ_col.take d hd).map (baseToDefAux P b syn bev).sigs))
        (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c f.val (Nat.le_of_lt f.isLt)) ++ extra)
          (bev.fe.np + (ev.ordBefore (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length + d))
        (OpenTerm.close bev.priv t)
        ((x.rename (Ren.liftN (Fin.cast hcut_len) d)).map (baseToDefAux P b syn bev).sigs) := by
      rw [← localTeleMap_ofCtx_cv]
      exact Reads.map (baseToDefAux_extends P b syn bev) hr1
    have hty2 := hty1.map (baseToDefAux P b syn bev)
    have hordCtx_wf : P.E[ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
        (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) ++ Δ_col.take d hd] ⊢ ok :=
      (teleWF_take_cv hΔ_col_wf d hd).appendCtxWF (collapseSubst_wf P ev _ _).1
    have hwf_d : ((defAuxEnv P b syn bev)[Γ_def ++ Δ_b.take d hd] ⊢ ok) ∧
        ((defAuxEnv P b syn bev)[Γ_def ++ Δ_b.take d hd] ⊢ (fun v => .var (ι_ren.liftN d v)) ⊣
          (ordCtx P ev (ordCut bev a c f.val (Nat.le_of_lt f.isLt))
            (ordCut_le_nf bev a c f.val (Nat.le_of_lt f.isLt)) ++ Δ_col.take d hd).map (baseToDefAux P b syn bev).sigs) := by
      rw [Ctx.map_append]
      have htake_eq : Δ_b.take d hd = Ctx.renameN ι_ren ((Δ_col.take d hd).map (baseToDefAux P b syn bev).sigs) := by
        rw [hΔ_b_eq, ctx_renameN_take_cv, ← ctx_map_take_cv]
      rw [htake_eq]
      exact ctx_renameN_wf_cv hΓ_def_wf hι_wf
        ((teleWF_take_cv hΔ_col_wf d hd).map (baseToDefAux P b syn bev))
    have hmap_lift := localMapT_liftN_cv
      (m₁ := bev.fe.np + (ev.ordBefore (ordCut bev a c f.val (Nat.le_of_lt f.isLt))).length)
      (m₂ := bev.fe.np + f.val) (d := d)
      (xs₁ := syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c f.val (Nat.le_of_lt f.isLt)))
      (xs₂ := ordIds) (extra := extra) (r := ι_ren)
      (by simp only [ordIdsBefore, List.length_append, List.length_map, hnp]; rfl)
      hordIds_len hex hnd_src_ex hnd_ex
      (ordToDefAuxRen_localMapT hlay bev hprov a c f.val (Nat.le_of_lt f.isLt))
    have hclClose : (OpenTerm.close bev.priv t).toOpen.ClosedAt 0 :=
      term_toOpen_closedAt (openTerm_close_closedAt bev.priv ht_cl)
    have hr3 := reads_rename_ofCtx hE_def (ι_ren.liftN d) hclClose
      (hordCtx_wf.map (baseToDefAux P b syn bev)) hwf_d.2 hmap_lift hr2 hty2
    rwa [← Expr.map_rename] at hr3
  -- Prove `hdoms_args` for each binder in `args_b`
  have hdoms_args : ∀ k : Fin args_b.length,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
        (.ofCtx (Γ_def ++ Ctx.take (Δ_b.castEnd (congrArg (bev.fe.np + f.val + ·) hargs_len.symm)) k.val (Nat.le_of_lt k.isLt)))
        (localMapT (ordIds ++ (args_b.take k.val).map Prod.fst) (bev.fe.np + f.val + k.val))
        (OpenTerm.close bev.priv (args_b[k]).2)
        (Ctx.proj k (Δ_b.castEnd (congrArg (bev.fe.np + f.val + ·) hargs_len.symm))) := by
    intro k
    rw [ctx_castEnd_take_eq_cv hargs_len.symm, ctx_castEnd_proj_eq_cv hargs_len.symm]
    let k_ar : Fin arity := k.cast hargs_len
    have hrk_ev := hargs_rd k_ar k.isLt
    rw [teleTake_eq_ctx_take_cv Δ_ev, teleAt_eq_ctx_proj_cv Δ_ev] at hrk_ev
    have htele_wf_k : TeleWF bev.fe.expEnv (fun _ => True)
        (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g_ev.val g_ev.isLt.le)
        (Δ_ev.take k.val (Nat.le_of_lt k_ar.isLt)) :=
      teleWF_take_cv hΔ_wf k.val (Nat.le_of_lt k_ar.isLt)
    obtain ⟨uk, hty_k_ev⟩ := teleWF_proj_sort_cv (ev.ctxWF_prefix g_ev.val g_ev.isLt.le) hΔ_wf k_ar
    have hnd_take_k : (syn.P.map Prod.fst ++ (fields_b.take g_ev.val).map Prod.fst ++ (args_b.take k.val).map Prod.fst).Nodup :=
      hnd_args_b.sublist (List.Sublist.append (List.Sublist.refl _) ((List.take_sublist _ _).map _))
    have hcol_k := reads_collapse_ord hlay bev j c_aux g_ev.val g_ev.isLt.le
      (k := k.val) (Δ := Δ_ev.take k.val (Nat.le_of_lt k_ar.isLt)) htele_wf_k
      (extraIds := (args_b.take k.val).map Prod.fst) (by simp only [List.length_map, List.length_take]; omega)
      hnd_take_k (hargs_b_cl _ (List.getElem_mem k.isLt))
      ((havPrivB.2.2.2 g).1 _ (List.getElem_mem k.isLt))
      (hargs_clean _ (List.getElem_mem k.isLt)).1
      (hargs_clean _ (List.getElem_mem k.isLt)).2
      hrk_ev hty_k_ev
    dsimp only at hcol_k
    have hcol_take_eq : collapseTele P ev g_ev.val g_ev.isLt.le (Δ_ev.take k.val (Nat.le_of_lt k_ar.isLt)) =
        Δ_col_raw.take k.val (Nat.le_of_lt k_ar.isLt) :=
      collapseTele_take_cv P ev g_ev.val g_ev.isLt.le Δ_ev k.val (Nat.le_of_lt k_ar.isLt)
    have hcol_proj_eq : (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Δ_ev.proj k_ar)).subst
        ((collapseSubst P ev g_ev.val g_ev.isLt.le).liftN k.val) = Δ_col_raw.proj k_ar :=
      collapseTele_proj_cv P ev g_ev.val g_ev.isLt.le Δ_ev k_ar
    rw [hcol_take_eq, hcol_proj_eq] at hcol_k
    have ⟨u_col, hty_col_k⟩ := teleWF_proj_sort_cv (collapseSubst_wf P ev g_ev.val g_ev.isLt.le).1 hΔ_col_raw_wf k_ar
    have hnd_ex_k : (ordIds ++ (args_b.take k.val).map Prod.fst).Nodup :=
      hnd_ord_argsB.sublist (List.Sublist.append (List.Sublist.refl _) ((List.take_sublist _ _).map _))
    have hnd_src_k : (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c f.val (Nat.le_of_lt f.isLt)) ++
        (args_b.take k.val).map Prod.fst).Nodup := by
      rw [ordCut_eq_evPos_cv bev a c f]
      exact hnd_take_k.sublist (List.Sublist.append (List.Sublist.append (List.Sublist.refl _)
        (ordIdsBefore_sublist_take_cv (bev := bev) j c_aux g_ev.val)) (List.Sublist.refl _))
    have hren := hren_ord_to_def k.val (Nat.le_of_lt k_ar.isLt) ((args_b.take k.val).map Prod.fst)
      (by simp only [List.length_map, List.length_take]; omega) hnd_ex_k hnd_src_k (args_b[k]).2
      (hargs_b_cl _ (List.getElem_mem k.isLt)) (Δ_col_raw.proj k_ar) (.sort u_col) hcol_k hty_col_k
    have hproj_eq : (((Δ_col_raw.proj k_ar).rename (Ren.liftN (Fin.cast hcut_len) k.val)).rename (ι_ren.liftN k.val)).map
        (baseToDefAux P b syn bev).sigs = Δ_b.proj (k.cast hargs_len.symm.symm) := by
      have h1 := ctx_renameN_proj_cv (Fin.cast hcut_len) Δ_col_raw k_ar
      have h2 := ctx_renameN_proj_cv ι_ren Δ_col k_ar
      dsimp only [Δ_b, tele, Δ_col]
      rw [ctx_map_proj_cv, h2, h1]
      rfl
    rwa [hproj_eq] at hren
  -- Prove `Reads` for `tail_b` as `e_tail_bc` in `defAuxEnv[Γ_def ++ Δ_b]`
  have hrtail_b : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
      (.ofCtx (Γ_def ++ Δ_b))
      (localMapT (ordIds ++ args_b.map Prod.fst) (bev.fe.np + f.val + arity))
      (OpenTerm.close bev.priv tail_b) e_tail_bc := by
    have htail_apps : tail_b = (OpenTermH.const hd_b (syn.universes.map .param)).apps (OpenTermH.vars syn.P ++ idx_b) := by
      have hsp_eq : ∀ (x : OpenTerm), (x.spine.1).apps x.spine.2 = x := by
        intro x; induction x with
        | app fn arg ih1 _ =>
          simp only [OpenTermH.spine, OpenTermH.apps, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact congrArg (OpenTermH.app · arg) ih1
        | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => rfl
      have h1 := hsp_eq tail_b
      rw [hsp_tailB] at h1
      exact h1.symm
    have hclose_apps : ∀ (fn : OpenTerm) (xs : List OpenTerm),
        OpenTerm.close bev.priv (fn.apps xs) =
          (xs.map (OpenTerm.close bev.priv)).foldl Term.app (OpenTerm.close bev.priv fn) := by
      intro fn xs; induction xs generalizing fn with
      | nil => rfl
      | cons x rest ih => exact ih (.app fn x)
    rw [htail_apps, hclose_apps]
    have hidx_len_eq : idx_b.length = bev.fe.nidx t' := by
      rw [bev.dims_idx t', ← htgt_val]
      cases tgt_syn <;> exact hidxB_len
    have hlen_app : ((OpenTermH.vars syn.P ++ idx_b).map (OpenTerm.close bev.priv)).length = bev.fe.np + bev.fe.nidx t' := by
      simp only [List.length_map, List.length_append, OpenTermH.vars, hnp, hidx_len_eq]
    have happs_cast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
        (g0 : Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity))
        (ys : Fin k₁ → Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity)),
        g0.apps ys = g0.apps (fun i : Fin k₂ => ys (i.cast hk.symm)) := fun hk _ _ => by subst hk; rfl
    dsimp only [e_tail_bc]
    rw [happs_cast hlen_app.symm]
    have hfold_rd : ∀ (ts : List Term) (t_fn : Term)
        (e_fn : Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity))
        (es : Fin ts.length → Expr (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val + arity)),
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ_def ++ Δ_b))
          (localMapT (ordIds ++ args_b.map Prod.fst) (bev.fe.np + f.val + arity)) t_fn e_fn →
        (∀ idx_i : Fin ts.length,
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ_b))
            (localMapT (ordIds ++ args_b.map Prod.fst) (bev.fe.np + f.val + arity)) (ts[idx_i]) (es idx_i)) →
        Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
          (.ofCtx (Γ_def ++ Δ_b))
          (localMapT (ordIds ++ args_b.map Prod.fst) (bev.fe.np + f.val + arity))
          (ts.foldl Term.app t_fn) (e_fn.apps es) := by
      intro ts; induction ts using List.reverseRecOn with
      | nil => intro t_fn e_fn es hfn _; rw [Expr.apps_zero]; exact hfn
      | append_singleton ts' t_last ih =>
        intro t_fn e_fn es hfn hts
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen_s : (ts' ++ [t_last]).length = ts'.length + 1 := by simp
        have happs_split : e_fn.apps es =
            .app (e_fn.apps (fun i : Fin ts'.length => es ⟨i.val, by rw [hlen_s]; omega⟩))
              (es ⟨ts'.length, by rw [hlen_s]; omega⟩) := by
          have h1 := happs_cast hlen_s e_fn es
          rw [h1, Expr.apps_last]
          rfl
        rw [happs_split]
        refine Reads.app (ih t_fn e_fn (fun i => es ⟨i.val, by rw [hlen_s]; omega⟩) hfn (fun i => ?_)) ?_
        · have hi := hts ⟨i.val, by rw [hlen_s]; omega⟩
          simpa [List.getElem_append_left i.isLt] using hi
        · have hl := hts ⟨ts'.length, by rw [hlen_s]; omega⟩
          simpa [List.getElem_append_right (Nat.le_refl ts'.length)] using hl
    refine hfold_rd _ _ _ _ ?_ ?_
    · -- Head `hd_b` reads as `e_hd`
      have hls : List.Forall₂ (ULevel.Denotes syn.universes) (syn.universes.map ULevel.param)
          ((List.finRange syn.universes.length).map Level.param) := by
        simpa [List.map_map, ULevel.ofRaw] using ulevel_denotes_params syn.universes
      cases tgt_syn with
      | inl s' =>
        have ht' : t' = Fin.castAdd syn.registry.length s' := Fin.ext htgt_val.symm
        have hts : toSortIdx b.types.length syn.registry.length t' = .inl s' := by rw [ht', toSortIdx_castAdd]
        dsimp only [e_hd]; rw [hts]
        simp only [memberHeadT, s'.isLt, ↓reduceDIte, Option.some.injEq] at hmemHd_b
        subst hmemHd_b
        have hcoord : (defAuxRoles P b syn bev).coord (b.types[s']).sig.name =
            some (.const .axiom syn.universes.length
              ((famAxHeadOf P.ζ syn.universes.length b.types.length s').map (pubToDefAux P b syn bev).sigs)) := by
          have hpub_c : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (b.types[s']).sig.name =
              some (.const .axiom syn.universes.length (famAxHeadOf P.ζ syn.universes.length b.types.length s')) :=
            axRoles_coord_fam P.ρ (fun s0 : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s0))
              (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
              (fun s0 => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s0)))
              b.types.length (Nat.le_refl _) s' s'.isLt
          have h1 := (pubToDefAux_extends P b syn bev).coord_mono (b.types[s']).sig.name
            (.const .axiom syn.universes.length (famAxHeadOf P.ζ syn.universes.length b.types.length s'))
            hpub_c
          simpa [RoleCoord.map] using h1
        have hhd : (defAuxRoles P b syn bev).head (b.types[s']).sig.name
            ((List.finRange syn.universes.length).map Level.param) =
            some (.const ((famAxHeadOf P.ζ syn.universes.length b.types.length s').map
              (pubToDefAux P b syn bev).sigs) Level.param) := by
          simp only [Roles.head, Bind.bind, hcoord, Option.bind_some, Roles.denote,
            listToFinFun_finRange_param, Option.map_some]
        simpa only [OpenTerm.close, SessionHead.close, Expr.wkClosed_eq_rename, Expr.rename, Fin.getElem_fin] using Reads.const hls hhd
      | inr k' =>
        have ht' : t' = Fin.natAdd b.types.length k' := Fin.ext htgt_val.symm
        have hts : toSortIdx b.types.length syn.registry.length t' = .inr k' := by rw [ht', toSortIdx_natAdd]
        dsimp only [e_hd]; rw [hts]
        have hnotlt : ¬ (b.types.length + k'.val < b.types.length) := by omega
        have hsub_k : b.types.length + k'.val - b.types.length = k'.val := by omega
        simp only [memberHeadT, hnotlt, ↓reduceDIte, hsub_k, k'.isLt, ↓reduceIte, Option.some.injEq] at hmemHd_b
        subst hmemHd_b
        have hcoord : (defAuxRoles P b syn bev).coord (bev.priv k'.val) =
            some (.const .def syn.universes.length (defAuxHead P b syn k')) := by
          change defAuxCoord P b syn bev (bev.priv k'.val) = _
          unfold defAuxCoord
          cases hf : (List.finRange syn.registry.length).find?
              (fun a' : Fin syn.registry.length => bev.priv a'.val == bev.priv k'.val) with
          | none =>
            have hfalse := List.find?_eq_none.mp hf k' (List.mem_finRange k')
            simp at hfalse
          | some a' =>
            have hbeq : (bev.priv a'.val == bev.priv k'.val) = true :=
              List.find?_some (p := fun a' : Fin syn.registry.length => bev.priv a'.val == bev.priv k'.val) hf
            have heq : a' = k' := Fin.ext (bev.priv_inj (beq_iff_eq.mp hbeq))
            subst heq; rfl
        have hhd : (defAuxRoles P b syn bev).head (bev.priv k'.val)
            ((List.finRange syn.universes.length).map Level.param) =
            some (.const (defAuxHead P b syn k') Level.param) := by
          simp only [Roles.head, Bind.bind, hcoord, Option.bind_some, Roles.denote,
            listToFinFun_finRange_param, Option.map_some]
        simpa only [OpenTerm.close, SessionHead.close, Expr.wkClosed_eq_rename, Expr.rename, Fin.getElem_fin] using Reads.const hls hhd
    · -- Arguments `OpenTermH.vars syn.P ++ idx_b` read as `Fin.append pVars_b idx_def`
      intro idx_i
      by_cases hlt : idx_i.val < bev.fe.np
      · have hcast_l : idx_i.cast hlen_app = Fin.castAdd (bev.fe.nidx t') ⟨idx_i.val, hlt⟩ := Fin.ext rfl
        rw [hcast_l, Fin.append_left]
        have hget : ((OpenTermH.vars syn.P ++ idx_b).map (OpenTerm.close bev.priv))[idx_i.val]'idx_i.isLt =
            .free (syn.P[idx_i.val]'(by omega)).1 := by
          rw [List.getElem_map, List.getElem_append_left (by simp [OpenTermH.vars, hnp]; exact hlt)]
          simp [OpenTermH.vars, OpenTerm.close]
        change Reads _ _ _ _ _ _ _ (((OpenTermH.vars syn.P ++ idx_b).map (OpenTerm.close bev.priv))[idx_i.val]'idx_i.isLt) _
        rw [hget]
        apply Reads.free
        have hget_ord : (ordIds ++ args_b.map Prod.fst)[idx_i.val]'(by simp [hordIds_len, hargs_len]; omega) =
            (syn.P[idx_i.val]'(by omega)).1 := by
          have h1 : idx_i.val < (syn.P.map Prod.fst).length := by simp [hnp]; exact hlt
          simp only [ordIds, List.append_assoc]
          rw [List.getElem_append_left h1, List.getElem_map]
        have hidx_f := list_idxOf?_eq_of_nodup_getElem_cv hnd_ord_argsB
          (by simp [hordIds_len, hargs_len]; omega : idx_i.val < (ordIds ++ args_b.map Prod.fst).length)
        rw [hget_ord] at hidx_f
        unfold localMapT
        simp only [hidx_f, show idx_i.val < bev.fe.np + f.val + arity by omega, ↓reduceDIte]
      · have hge : bev.fe.np ≤ idx_i.val := Nat.le_of_not_lt hlt
        have hi_lt : idx_i.val - bev.fe.np < bev.fe.nidx t' := by
          have hlt_i : idx_i.val < bev.fe.np + bev.fe.nidx t' := hlen_app ▸ idx_i.isLt
          omega
        let i_idx : Fin (bev.fe.nidx t') := ⟨idx_i.val - bev.fe.np, hi_lt⟩
        have hcast_r : idx_i.cast hlen_app = Fin.natAdd bev.fe.np i_idx := Fin.ext (by simp [i_idx]; omega)
        rw [hcast_r, Fin.append_right]
        have hget : ((OpenTermH.vars syn.P ++ idx_b).map (OpenTerm.close bev.priv))[idx_i.val]'idx_i.isLt =
            OpenTerm.close bev.priv (idx_b[i_idx.val]'(by omega)) := by
          rw [List.getElem_map, List.getElem_append_right (by simp [OpenTermH.vars, hnp]; exact hge)]
          simp [OpenTermH.vars, hnp, i_idx]
        change Reads _ _ _ _ _ _ _ (((OpenTermH.vars syn.P ++ idx_b).map (OpenTerm.close bev.priv))[idx_i.val]'idx_i.isLt) _
        rw [hget]
        have hri_ev := hidx_rd i_idx (by omega)
        -- Extract typing of `κ i_idx` from `famAx_apps_inv`
        have hty_ki_ev : ∃ T_ev, bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g_ev.val g_ev.isLt.le ++ Δ_ev] ⊢ κ i_idx : T_ev := by
          have hΓev_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
              teleTake ev.Φ g_ev.val g_ev.isLt.le ++ Δ_ev] ⊢ ok :=
            bev.fe.exp_to_tele_ctxWF (hΔ_wf.appendCtxWF (ev.ctxWF_prefix g_ev.val g_ev.isLt.le))
          have hpi_ty : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
              teleTake ev.Φ g_ev.val g_ev.isLt.le] ⊢
              Δ_ev.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t').apps
                (Fin.append (paramVars bev.fe.np (by omega)) κ)) : .sort (ev.u g_ev) :=
            bev.fe.exp_to_tele hconv_ev.right
          obtain ⟨_, hBody⟩ := pi_body_sort hpi_ty
          obtain ⟨hArgs_exp, _⟩ := famAx_apps_inv P.wf bev.fe hΓev_wf t' (paramVars bev.fe.np (by omega)) κ hBody
          have hki := hArgs_exp (Fin.natAdd bev.fe.np i_idx)
          rw [Fin.append_right] at hki
          exact ⟨_, bev.fe.tele_to_exp hki⟩
        obtain ⟨T_ev, hty_ki_ev⟩ := hty_ki_ev
        have hidx_cl : (idx_b[i_idx.val]'(by omega)).ClosedAt 0 := by
          have hcl_app := (closedAt_apps_iff_cv.mp (htail_apps ▸ htail_b_cl)).2
          exact hcl_app _ (List.mem_append_right _ (List.getElem_mem (by omega)))
        have hidx_avPriv : (idx_b[i_idx.val]'(by omega)).AvoidsPriv bev.priv := by
          have hav_tail : tail_b.AvoidsPriv bev.priv := (havPrivB.2.2.2 g).2.1
          rw [htail_apps, avoidsPriv_apps_iff_cv] at hav_tail
          exact hav_tail.2 _ (List.mem_append_right _ (List.getElem_mem (by omega)))
        have hcol_i := reads_collapse_ord hlay bev j c_aux g_ev.val g_ev.isLt.le
          (k := arity) (Δ := Δ_ev) hΔ_wf
          (extraIds := args_b.map Prod.fst) (by simp [hargs_len])
          hnd_args_b hidx_cl hidx_avPriv
          (hidxB_clean _ (List.getElem_mem (by omega))).1
          (hidxB_clean _ (List.getElem_mem (by omega))).2
          hri_ev hty_ki_ev
        have hty_ki_col := hSub_col_raw (Fin.natAdd bev.fe.np i_idx)
        rw [Fin.append_right] at hty_ki_col
        have hnd_src_all : (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c f.val (Nat.le_of_lt f.isLt)) ++
            args_b.map Prod.fst).Nodup := by
          rw [ordCut_eq_evPos_cv bev a c f]
          exact hnd_args_b.sublist (List.Sublist.append (List.Sublist.append (List.Sublist.refl _)
            (ordIdsBefore_sublist_take_cv (bev := bev) j c_aux g_ev.val)) (List.Sublist.refl _))
        have hren_i := hren_ord_to_def arity le_rfl (args_b.map Prod.fst) (by simp [hargs_len])
          hnd_ord_argsB hnd_src_all (idx_b[i_idx.val]'(by omega)) hidx_cl (κ_col_raw i_idx) _
          (by simpa only [ctx_take_refl_cv] using hcol_i)
          (by simpa only [ctx_take_refl_cv] using hty_ki_col)
        simpa only [ctx_take_refl_cv, idx_def, κ_col] using hren_i
  -- Assemble `Reads` for `t_b := bindRaw false args_b tail_b` as `Ctx.pi e_tail_bc Δ_b`
  let t_b := OpenTermH.bindRaw false args_b tail_b
  let e_def := Ctx.pi e_tail_bc Δ_b
  have hr_edef_tb : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup (.ofCtx Γ_def)
      (localMapT ordIds (bev.fe.np + f.val)) (OpenTerm.close bev.priv t_b) e_def := by
    have hrt_cast : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup
        (.ofCtx (Γ_def ++ Δ_b.castEnd (by omega : bev.fe.np + f.val + arity = bev.fe.np + f.val + args_b.length)))
        (localMapT (ordIds ++ args_b.map Prod.fst) (bev.fe.np + f.val + args_b.length))
        (OpenTerm.close bev.priv tail_b)
        (e_tail_bc.rename (Fin.cast (by omega : bev.fe.np + f.val + arity = bev.fe.np + f.val + args_b.length))) := by
      have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
          (x : Expr (defAuxSigs P b syn) syn.universes.length m₁),
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ)) (localMapT (ordIds ++ args_b.map Prod.fst) m₁) (OpenTerm.close bev.priv tail_b) x →
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ.castEnd h)) (localMapT (ordIds ++ args_b.map Prod.fst) m₂)
            (OpenTerm.close bev.priv tail_b) (x.rename (Fin.cast h)) := by
        intro m₁ _ h _ _ hr0; subst h
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id]; exact hr0
      exact hgo (by omega) Δ_b e_tail_bc hrtail_b
    have hmk := reads_bindRaw_mk_cv (Γ := Γ_def) (priv := bev.priv) hordIds_len hnd_ord_argsB
      hargs_b_cl htail_b_cl hdoms_args hrt_cast
    rwa [ctx_castEnd_pi_cv] at hmk
  -- 5. Bridge `t_b` to `t_b_c := bindRaw false bs_b tail_b_c` and invert via `reads_bindRaw_inv`
  let t_b_c := OpenTermH.bindRaw false bs_b tail_b_c
  have htbc_lvlEq : OpenTermH.LvlMapEq t_b t_b_c := by
    have hrev : List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) args_b bs_b := by
      have hgo : ∀ {xs ys : List OpenBinderT},
          List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) xs ys →
          List.Forall₂ (fun p q => p.1 = q.1 ∧ OpenTermH.LvlMapEq p.2 q.2) ys xs := by
        intro xs ys h; induction h with
        | nil => exact .nil
        | cons h1 _ ih => exact .cons ⟨h1.1.symm, openTermH_lvlMapEq_symm h1.2⟩ ih
      exact hgo hbs_b_lvl
    exact openTerm_lvlMapEq_bindRaw_cv hrev (openTermH_lvlMapEq_symm htail_b_lvl)
  have hdomB_lvl : Term.LevelsIn syn.universes (OpenTerm.close bev.priv (fields_b[g]).2) :=
    reads_levelsIn_cv (bev.reads.2.1 j c_aux g).1.1
  have ⟨hbsB_lvlIn, htailBc_lvlIn⟩ := canonWalk_levelsIn_cv
    (fun r hr v hints hk hu hp => (pred_defRows_specOrigin_cv bev r hr v hints hk hu hp).2.2.1) hcw_b hdomB_lvl
  have htbc_lvlIn : Term.LevelsIn syn.universes (OpenTerm.close bev.priv t_b_c) :=
    openTerm_levelsIn_bindRaw_cv hbsB_lvlIn htailBc_lvlIn
  have hr_edef_tbc : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup (.ofCtx Γ_def)
      (localMapT ordIds (bev.fe.np + f.val)) (OpenTerm.close bev.priv t_b_c) e_def :=
    reads_lvlMapEq_exists bev.universes_nodup htbc_lvlEq htbc_lvlIn hr_edef_tb
  have hnd_ord_bsb : (ordIds ++ bs_b.map Prod.fst).Nodup := by
    have hfstEq : bs_b.map Prod.fst = args_b.map Prod.fst := by
      apply List.ext_getElem (by simp only [List.length_map]; exact hbs_b_lvl.length_eq)
      intro i h1 h2; simp only [List.getElem_map]
      exact ((List.forall₂_iff_get.mp hbs_b_lvl).2 i (by simp only [List.length_map] at h1; exact h1)
        (by simp only [List.length_map] at h2; exact h2)).1
    rwa [hfstEq]
  obtain ⟨Δ_b', e_tail_bc', u_bc', hpi_b_eq, hΓ_b', hty_bc', hdoms_b', hrtail_bc'⟩ :=
    reads_bindRaw_inv hordIds_len hnd_ord_bsb hΓ_def_wf hbs_b_cl htail_bc_cl
      hr_edef_tbc hty_pi
  -- 6. Run `aux_ord_walk_setup` + `canonWalk_partialRepl_compare`!
  obtain ⟨s_0, bs_s0, tail_s0, uK, bK_g, Δ_s0, e_tail_s0, u_tail,
      hgK, hPR0, hcw_s0, hnames_align, hnd_ord_bs0, hs0_lvl,
      hΓ_s0, hty_s0, hdoms_s0, hrtail_s0, hpi_conv⟩ :=
    aux_ord_walk_setup hlay bev hprov a c f
  have hregClosed_b := (reg_closed_and_former_cv hlay bev).1
  have hs0_cl : s_0.ClosedAt 0 :=
    partialRepl_closedAt_bwd_cv (fun a' p hp => (hregClosed_b a' p hp).1) hPR0 hdomB_cl
  have ⟨hbs_s0_cl, htail_s0_cl⟩ := canonWalk_closedAt_cv pred_defRows_closedAt_cv hcw_s0 hs0_cl
  have hnames_s0_b : ∀ k (hk1 : k < bs_s0.length) (hk2 : k < bs_b.length),
      (bs_s0[k]'hk1).1 = (bs_b[k]'hk2).1 := by
    intro k hk1 hk2
    have hlen : bs_b.length = args_b.length := hbs_b_lvl.length_eq
    have hk2' : k < args_b.length := by omega
    have h1 := hnames_align k hk1 hk2'
    have h2 := ((List.forall₂_iff_get.mp hbs_b_lvl).2 k hk2 hk2').1
    exact h1.trans h2.symm
  have hcmp := canonWalk_partialRepl_compare P.denotes.nodup
    (reg_closed_and_former_cv hlay bev).1 (reg_closed_and_former_cv hlay bev).2
    hcw_s0 hcw_b hPR0 hnames_s0_b
  have hparam_def := defAux_paramWF_ordCtx (bev := bev) a c f.val (Nat.le_of_lt f.isLt) (m := 0) (Δ := .nil) hΓ_def_wf
  have hP_ordIds : ∀ q : Fin bev.fe.np, ordIds[q.val]'(by omega) = (syn.P[q.val]'(by omega)).1 := fun q => by
    have h1 : q.val < (syn.P.map Prod.fst).length := by simp [hnp]
    simp only [ordIds]
    rw [List.getElem_append_left h1, List.getElem_map]
  -- Combine into `ty_defAux ≡ e_def typ` in `defAuxEnv[Γ_def]`
  have hconv_defAux : (defAuxEnv P b syn bev)[Γ_def] ⊢
      ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
        (pubToDefAux P b syn bev).sigs ≡ e_def typ := by
    rcases hcmp with
      ⟨bs_b1, bs_b2, b_m, hbsp, hm, hpr_m, hcw_b2⟩ |
      ⟨bs_s1, bs_s2, s_j, _, _, _, _, hstopJ⟩
    · -- **Subcase A:** identical to `aux_ord_nonChild_step_cv`!
      have hlen_b1 : bs_b1.length = bs_s0.length := hm.length_eq.symm
      have hlen_bsb : bs_b.length = bs_s0.length + bs_b2.length := by
        rw [hbsp, List.length_append, hlen_b1]
      have hcast_eq : bev.fe.np + f.val + bs_b.length = bev.fe.np + f.val + bs_s0.length + bs_b2.length := by omega
      obtain ⟨Δ_b1, Δ_b2, hΔb_split⟩ := ctx_split_cv (Δ_b'.castEnd hcast_eq)
      have hΓ_b_split : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1 ++ Δ_b2] ⊢ ok := by
        rw [Tele.append_assoc, ← hΔb_split]
        have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁),
            (defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ ok →
            (defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd h] ⊢ ok := by
          intro _ _ h _ hwf; subst h; exact hwf
        exact hgo hcast_eq Δ_b' hΓ_b'
      have hΓ_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢ ok := by
        have h := ctx_wf_take_cv hΓ_b_split 0 (Nat.zero_le _)
        simpa [Ctx.take_zero] using h
      have hbs_b1_cl : ∀ p ∈ bs_b1, p.2.ClosedAt 0 := fun p hp =>
        hbs_b_cl p (hbsp ▸ List.mem_append_left _ hp)
      have hnd_ord_b1 : (ordIds ++ bs_b1.map Prod.fst).Nodup :=
        hnd_ord_bsb.sublist (List.Sublist.append (List.Sublist.refl _)
          (hbsp ▸ (List.sublist_append_left bs_b1 bs_b2).map _))
      have hdoms_b1 : ∀ k : Fin bs_b1.length,
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ_b1.take k.val (Nat.le_of_lt (by omega))))
            (localMapT (ordIds ++ (bs_b1.take k.val).map Prod.fst) (bev.fe.np + f.val + k.val))
            (OpenTerm.close bev.priv (bs_b1[k]).2) (Δ_b1.proj (k.cast hlen_b1)) := by
        intro k
        have hk_b : k.val < bs_b.length := by omega
        have hrk := hdoms_b' ⟨k.val, hk_b⟩
        have htake_bs : bs_b.take k.val = bs_b1.take k.val := by
          rw [hbsp, List.take_append_of_le_length (by omega)]
        have hget_bs : bs_b[k.val]'hk_b = bs_b1[k] := by
          simp only [hbsp, Fin.getElem_fin, List.getElem_append_left k.isLt]
        have htake_Δ : Δ_b'.take k.val (Nat.le_of_lt hk_b) = Δ_b1.take k.val (by omega) := by
          have h1 := ctx_castEnd_take_eq_cv hlen_bsb Δ_b' k.val (by omega)
          have h2 : (Δ_b'.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_bsb) :
              Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
                (bev.fe.np + f.val + (bs_s0.length + bs_b2.length))) =
              (Δ_b1 ++ Δ_b2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_s0.length bs_b2.length) := by
            rw [← hΔb_split, tele_castEnd_trans_cv]
          rw [h2, ctx_take_append_left_cv Δ_b1 Δ_b2 k.val (by omega) (by omega)] at h1
          exact h1.symm
        have hproj_Δ : Δ_b'.proj ⟨k.val, hk_b⟩ = Δ_b1.proj (k.cast hlen_b1) := by
          have h1 := ctx_castEnd_proj_eq_cv hlen_bsb Δ_b' ⟨k.val, by omega⟩
          have h2 : (Δ_b'.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_bsb) :
              Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
                (bev.fe.np + f.val + (bs_s0.length + bs_b2.length))) =
              (Δ_b1 ++ Δ_b2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_s0.length bs_b2.length) := by
            rw [← hΔb_split, tele_castEnd_trans_cv]
          rw [h2] at h1
          exact h1.symm.trans (ctx_proj_append_left_cv Δ_b1 Δ_b2 (k.cast hlen_b1))
        simp only [Fin.getElem_fin] at hrk
        rw [htake_bs, hget_bs, htake_Δ, hproj_Δ] at hrk
        exact hrk
      have heq_b1 : CtxEquiv (defAuxEnv P b syn bev) (Γ_def ++ Δ_s0) (Γ_def ++ Δ_b1) :=
        matchedBinders_defAux_equiv hlay bev hgK (Nat.le_add_right _ _) hΓ_def_wf hparam_def
          hordIds_len hP_ordIds hm hbs_s0_cl hbs_b1_cl hnd_ord_b1 hΓ_s0 hΓ_b1 hdoms_s0 hdoms_b1
      have hrtail_s0_b1 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
          syn.universes bev.universes_nodup (.ofCtx (Γ_def ++ Δ_b1))
          (localMapT (ordIds ++ bs_b1.map Prod.fst) (bev.fe.np + f.val + bs_s0.length))
          (OpenTerm.close bev.priv tail_s0) e_tail_s0 := by
        have hfst : bs_s0.map Prod.fst = bs_b1.map Prod.fst := by
          apply List.ext_getElem (by simp [hm.length_eq])
          intro i h1 h2; simp only [List.getElem_map]
          exact ((List.forall₂_iff_get.mp hm).2 i (by simpa using h1) (by simpa using h2)).1
        rw [← hfst]
        exact reads_ofCtx_ctxEquiv_cv hE_def bev.universes_nodup hΓ_s0 hΓ_b1 heq_b1 hrtail_s0 hty_s0
      have hty_s0_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢ e_tail_s0 : .sort u_tail :=
        ctxEquiv_toRight heq_b1 hty_s0
      have hparam_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢
          (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣
          (bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs :=
        defAux_paramWF_ordCtx (bev := bev) a c f.val (Nat.le_of_lt f.isLt) (m := bs_s0.length) (Δ := Δ_b1) hΓ_b1
      have hP_b1 : ∀ q : Fin bev.fe.np,
          localMapT (ordIds ++ bs_b1.map Prod.fst) (bev.fe.np + f.val + bs_s0.length)
            (syn.P[q.val]'(by omega)).1 = some ⟨q.val, by omega⟩ := fun q => by
        have hlen : (ordIds ++ bs_b1.map Prod.fst).length = bev.fe.np + f.val + bs_s0.length := by
          simp only [List.length_append, List.length_map, hordIds_len, hlen_b1]
        have hget : (ordIds ++ bs_b1.map Prod.fst)[q.val]'(by omega) = (syn.P[q.val]'(by omega)).1 := by
          rw [List.getElem_append_left (by omega)]; exact hP_ordIds q
        have hidx := list_idxOf?_eq_of_nodup_getElem_cv hnd_ord_b1 (by omega : q.val < (ordIds ++ bs_b1.map Prod.fst).length)
        rw [hget] at hidx
        unfold localMapT; simp [hidx, show q.val < bev.fe.np + f.val + bs_s0.length by omega]
      obtain ⟨e_bm, hr_bm, hdeq_bm⟩ := PartialRepl.reads_exists hlay hpr_m
        (by rw [localTele_ofCtx_toCtx]; exact hΓ_b1) (by omega) (by omega) hP_b1
        (fun _ => by rw [localTele_ofCtx_letSubst]; rfl) (by rw [localTele_ofCtx_toCtx]; exact hparam_b1)
        hrtail_s0_b1 (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_s0_b1)
      simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hdeq_bm
      have hbm_cl : b_m.ClosedAt 0 := partialRepl_closedAt_cv hpr_m htail_s0_cl
      have hnd_b1_b2 : ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst).Nodup := by
        simpa only [hbsp, List.map_append, List.append_assoc] using hnd_ord_bsb
      have hlen_ord_b1 : (ordIds ++ bs_b1.map Prod.fst).length = bev.fe.np + f.val + bs_s0.length := by
        simp only [List.length_append, List.length_map, hordIds_len, hlen_b1]
      obtain ⟨_, _, Δ_b2', e_tail_bc2', u_bc2', hΓ_b2', hty_bc2', hdoms_b2', hrtail_bc2', _, hdeq_walk⟩ :=
        canonWalk_reads_bindRaw hE_def hdefs_def hgB bev.universes_nodup hcw_b2
          hlen_ord_b1 hnd_b1_b2 hΓ_b1 hbm_cl hr_bm hdeq_bm.right
      let e_tail_bc_cast := e_tail_bc'.rename (Fin.cast hcast_eq)
      have hty_bc_cast : (defAuxEnv P b syn bev)[(Γ_def ++ Δ_b1) ++ Δ_b2] ⊢ e_tail_bc_cast : .sort u_bc' := by
        have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
            (x : Expr (defAuxSigs P b syn) syn.universes.length m₁),
            ((defAuxEnv P b syn bev)[Γ_def ++ Δ] ⊢ x : .sort u_bc') →
            ((defAuxEnv P b syn bev)[Γ_def ++ Δ.castEnd h] ⊢ x.rename (Fin.cast h) : .sort u_bc') := by
          intro m₁ _ h _ _ ht; subst h
          have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
          rw [hid, Expr.rename_id]; exact ht
        have h1 := hgo hcast_eq Δ_b' e_tail_bc' hty_bc'
        rwa [hΔb_split, ← Tele.append_assoc] at h1
      have hrtail_bc_cast : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
          syn.universes bev.universes_nodup (.ofCtx ((Γ_def ++ Δ_b1) ++ Δ_b2))
          (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst)
            (bev.fe.np + f.val + bs_s0.length + bs_b2.length))
          (OpenTerm.close bev.priv tail_b_c) e_tail_bc_cast := by
        have hxs_eq : ordIds ++ bs_b.map Prod.fst = (ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst := by
          simp only [ordIds, hbsp, List.map_append, List.append_assoc]
        have hrt0 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx (Γ_def ++ Δ_b'))
            (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst) (bev.fe.np + f.val + bs_b.length))
            (OpenTerm.close bev.priv tail_b_c) e_tail_bc' := by
          rw [← hxs_eq]; exact hrtail_bc'
        have hgo : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (Δ : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
            (x : Expr (defAuxSigs P b syn) syn.universes.length m₁) (xs : List Nat),
            Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
              (.ofCtx (Γ_def ++ Δ)) (localMapT xs m₁) (OpenTerm.close bev.priv tail_b_c) x →
            Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
              (.ofCtx (Γ_def ++ Δ.castEnd h)) (localMapT xs m₂) (OpenTerm.close bev.priv tail_b_c) (x.rename (Fin.cast h)) := by
          intro m₁ _ h _ _ _ hr; subst h
          have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
          rw [hid, Expr.rename_id]; exact hr
        have h1 := hgo hcast_eq Δ_b' e_tail_bc' ((ordIds ++ bs_b1.map Prod.fst) ++ bs_b2.map Prod.fst) hrt0
        rwa [hΔb_split, ← Tele.append_assoc] at h1
      have hdoms_b2 : ∀ k : Fin bs_b2.length,
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
            (.ofCtx ((Γ_def ++ Δ_b1) ++ Δ_b2.take k.val (Nat.le_of_lt k.isLt)))
            (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ (bs_b2.take k.val).map Prod.fst)
              (bev.fe.np + f.val + bs_s0.length + k.val))
            (OpenTerm.close bev.priv (bs_b2[k]).2) (Δ_b2.proj k) := by
        intro k
        have hk_b : bs_s0.length + k.val < bs_b.length := by omega
        have hrk := hdoms_b' ⟨bs_s0.length + k.val, hk_b⟩
        simp only [Fin.getElem_fin] at hrk
        have hget_bs : bs_b[bs_s0.length + k.val]'hk_b = bs_b2[k] := by
          simp only [hbsp, List.getElem_append_right (by omega : bs_b1.length ≤ bs_s0.length + k.val),
            hlen_b1, Nat.add_sub_cancel_left]; rfl
        have htake_bs : bs_b.take (bs_s0.length + k.val) = bs_b1 ++ bs_b2.take k.val := by
          rw [hbsp, List.take_append, hlen_b1, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
        have hassoc : bev.fe.np + f.val + (bs_s0.length + k.val) = bev.fe.np + f.val + bs_s0.length + k.val :=
          (Nat.add_assoc _ _ _).symm
        rw [hget_bs, htake_bs, List.map_append, ← List.append_assoc] at hrk
        have htr : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂)
            (ΔL : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₁)
            (ΔR : Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val) m₂)
            (x : Expr (defAuxSigs P b syn) syn.universes.length m₁)
            (y : Expr (defAuxSigs P b syn) syn.universes.length m₂)
            (hΔ : ΔL.castEnd h = ΔR) (hx : x.rename (Fin.cast h) = y),
            Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
              (.ofCtx (Γ_def ++ ΔL)) (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ (bs_b2.take k.val).map Prod.fst) m₁)
              (OpenTerm.close bev.priv (bs_b2[k]).2) x →
            Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes bev.universes_nodup
              (.ofCtx (Γ_def ++ ΔR)) (localMapT ((ordIds ++ bs_b1.map Prod.fst) ++ (bs_b2.take k.val).map Prod.fst) m₂)
              (OpenTerm.close bev.priv (bs_b2[k]).2) y := by
          intro m₁ _ h _ _ _ _ hΔ hx hr; subst h; subst hΔ
          have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
          rw [hid, Expr.rename_id] at hx; subst hx; exact hr
        have hcast_back : (Δ_b'.castEnd (congrArg (bev.fe.np + f.val + ·) hlen_bsb) :
            Ctx (defAuxSigs P b syn) syn.universes.length (bev.fe.np + f.val)
              (bev.fe.np + f.val + (bs_s0.length + bs_b2.length))) =
            (Δ_b1 ++ Δ_b2).castEnd (Nat.add_assoc (bev.fe.np + f.val) bs_s0.length bs_b2.length) := by
          rw [← hΔb_split, tele_castEnd_trans_cv]
        have hrk' := htr hassoc (Δ_b'.take (bs_s0.length + k.val) (Nat.le_of_lt hk_b))
          (Δ_b1 ++ Δ_b2.take k.val (Nat.le_of_lt k.isLt))
          (Δ_b'.proj ⟨bs_s0.length + k.val, hk_b⟩) (Δ_b2.proj k)
          (by
            have h1 := ctx_castEnd_take_eq_cv hlen_bsb Δ_b' (bs_s0.length + k.val) (by omega)
            rw [hcast_back] at h1
            rw [← h1]
            exact ctx_take_append_right_cv Δ_b1 Δ_b2 k.val (Nat.le_of_lt k.isLt))
          (by
            have h1 := ctx_castEnd_proj_eq_cv hlen_bsb Δ_b' ⟨bs_s0.length + k.val, by omega⟩
            rw [hcast_back] at h1
            have h2 := ctx_proj_append_right_cv Δ_b1 Δ_b2 k
            exact (congrArg (Expr.rename (Fin.cast hassoc)) h1.symm).trans h2)
          hrk
        rwa [← Tele.append_assoc] at hrk'
      have ⟨_, _, hpi_b2_eq⟩ := reads_same_tele_defeq_cv hE_def bev.universes_nodup
        (ctxEquiv_refl hΓ_b1) hΓ_b2' hΓ_b_split hty_bc2' hty_bc_cast
        hdoms_b2' hdoms_b2 hrtail_bc2' hrtail_bc_cast
      have htail_conv_b1 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_b1] ⊢
          e_tail_s0 ≡ Ctx.pi e_tail_bc_cast Δ_b2 typ :=
        TypeEqR.trans (.single ⟨u_tail, hdeq_bm.trans hdeq_walk⟩) hpi_b2_eq
      have htail_conv_s0 : (defAuxEnv P b syn bev)[Γ_def ++ Δ_s0] ⊢
          e_tail_s0 ≡ Ctx.pi e_tail_bc_cast Δ_b2 typ :=
        typeEq_map_ctx (ctxEquiv_toRight (ctxEquiv_symm heq_b1)) htail_conv_b1
      have hpi_s0_to_b : (defAuxEnv P b syn bev)[Γ_def] ⊢
          Ctx.pi e_tail_s0 Δ_s0 ≡ Ctx.pi (Ctx.pi e_tail_bc_cast Δ_b2) Δ_b1 typ :=
        ctx_pi_typeEq_ctxEquiv_cv hΓ_s0 hΓ_b1 heq_b1 htail_conv_s0
      have hpi_reassoc : Ctx.pi (Ctx.pi e_tail_bc_cast Δ_b2) Δ_b1 = e_def := by
        rw [← ctx_pi_append_cv, ← hΔb_split, ctx_castEnd_pi_cv, ← hpi_b_eq]
      rw [hpi_reassoc] at hpi_s0_to_b
      exact hpi_conv.trans hpi_s0_to_b
    · -- **Subcase B:** absurd since `tail_b_c` has spine head `.name (b.types[s'])` or `.priv k'`!
      exfalso
      have hspLvl := openTermH_lvlMapEq_spine htail_b_lvl
      rw [hsp_tailB] at hspLvl
      rcases hstopJ with ⟨b', hstepB⟩ | ⟨A, B, hpi⟩
      · rcases hstepB with ⟨_, _, _, _, hsp', _⟩ | ⟨_, _, _, _, hsp', _⟩ | ⟨nm', _, _, r', _, _, hsp', hr', hnm', _, _⟩
        · have h1 := congrArg Prod.fst hsp'; rw [h1] at hspLvl; cases hspLvl.1
        · have h1 := congrArg Prod.fst hsp'; rw [h1] at hspLvl; cases hspLvl.1
        · have h1 := congrArg Prod.fst hsp'; rw [h1] at hspLvl
          cases hspLvl.1
          cases tgt_syn with
          | inl s_b =>
            simp only [memberHeadT, s_b.isLt, ↓reduceDIte, Option.some.injEq] at hmemHd_b
            injection hmemHd_b with hnmEq
            have hnotMem : (b.types[s_b]).sig.name ∉ P.rows.map (·.name) := by
              apply bev.names_fresh
              apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
              exact List.mem_ofFn.mpr ⟨s_b, rfl⟩
            exact hnotMem (hnmEq ▸ hnm' ▸ List.mem_map_of_mem hr')
          | inr k'' =>
            have hlt : ¬ (b.types.length + k''.val < b.types.length) := by omega
            have hsub : b.types.length + k''.val - b.types.length = k''.val := by omega
            simp only [memberHeadT, hlt, ↓reduceDIte, hsub, k''.isLt] at hmemHd_b
            cases hmemHd_b
      · rw [hpi] at hspLvl
        simp only [OpenTermH.spine] at hspLvl
        cases hspLvl.1
  -- 7. Transport `hconv_defAux` to `.noRec` and β-reduce `extTerm_apps_defeqNoRec`!
  have hnoRec1 := defAux_to_noRec_typeEq_cv hlay hconv_defAux
  rw [defAuxOrdCtx_to_ctorOrdCtx, primMap_unfoldDefAux_substParams_cv] at hnoRec1
  dsimp only [e_def, e_tail_bc, Δ_b] at hnoRec1
  rw [primMap_unfoldDefAux_pi_cv, primMap_unfoldDefAux_baseCtx_cv,
    primMap_unfoldDefAux_apps_cv, primMap_unfoldDefAux_targetHead_cv] at hnoRec1
  -- Simplify the applied arguments and run `extTerm_apps_defeqNoRec`!
  have hargs_simp : (fun w => primMap P b syn bev (unfoldDefAux P b syn bev (Fin.append pVars_b idx_def w))) =
      Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length _))
        (fun i : Fin (bev.fe.nidx t') =>
          ((indices₀ (i.cast hnidx_eq.symm)).map (.step .refl))) := by
    funext w
    cases w using Fin.addCases with
    | left q =>
      simp only [Fin.append_left, pVars_b, unfoldDefAux, primMap, axMap]
    | right i =>
      simp only [Fin.append_right, idx_def, indices₀]
      rw [primMap_unfoldDefAux_base_cv]
      have hcast_id : (i.cast hnidx_eq.symm).cast hnidx_eq = i := Fin.ext rfl
      rw [hcast_id]
  rw [hargs_simp] at hnoRec1
  -- Build `hSub_noRec` for `extTerm_apps_defeqNoRec`
  have hSub_noRec : SubstWFR (P.E.snoc (.inductive I)) .noRec
      ((bev.fe.params ++ bev.fe.indices t').map (Sigs.Prefix.step (sig := .inductive ι) .refl))
      (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt) ++ tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
      (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length _))
        (fun i : Fin (bev.fe.nidx t') => (indices₀ (i.cast hnidx_eq.symm)).map (.step .refl))) := by
    intro w
    have hw := primMap_defeq P b syn bev (unfoldDefAux_defeq hlay (hSub_def w))
    have hctx_eq : primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev (Γ_def ++ Δ_b)) =
        st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt) ++ tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
      rw [unfoldDefAuxCtx_append_cv, primMapCtx_append_cv, defAuxOrdCtx_to_ctorOrdCtx,
        primMap_unfoldDefAux_baseCtx_cv]
      rfl
    have hty_w : primMap P b syn bev (unfoldDefAux P b syn bev
        ((((bev.fe.params ++ bev.fe.indices t').map (baseToDefAux P b syn bev).sigs).get w).subst
          (Fin.append pVars_b idx_def))) =
        (((bev.fe.params ++ bev.fe.indices t').map (.step .refl)).get w).subst
          (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length _))
            (fun i : Fin (bev.fe.nidx t') => (indices₀ (i.cast hnidx_eq.symm)).map (.step .refl))) := by
      rw [Ctx.get_map, Ctx.get_map, primMap_unfoldDefAux_subst_base_cv, hargs_simp]
    have htm_w : primMap P b syn bev (unfoldDefAux P b syn bev (Fin.append pVars_b idx_def w)) =
        Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length _))
          (fun i : Fin (bev.fe.nidx t') => (indices₀ (i.cast hnidx_eq.symm)).map (.step .refl)) w :=
      congrFun hargs_simp w
    rw [hctx_eq, hty_w, htm_w] at hw
    exact hw
  have hidx_cast : (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t') =
      NestedTarget.nindices (nestedStates P b syn bev) tgt_syn :=
    (blockSig_allNindices_toSortIdx P b syn bev t').trans hnidx_eq.symm
  have hfn_beta : (fun i : Fin (bev.fe.nidx t') =>
      (indices₀ ((i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm).cast hidx_cast)).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)) =
      (fun i : Fin (bev.fe.nidx t') =>
        (indices₀ (i.cast hnidx_eq.symm)).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) :=
    funext fun i => congrArg (fun x => (indices₀ x).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) (Fin.ext rfl)
  have hbeta := extTerm_apps_defeqNoRec P b syn bev hlay
    (Γ := st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt) ++ tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
    t'
    (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
    (fun i => (indices₀ (i.cast hidx_cast)).map (Sigs.Prefix.step (sig := .inductive ι) .refl))
    (by rw [hfn_beta]; exact hSub_noRec)
  rw [hfn_beta] at hbeta
  have hsort_eq : ((P.E.snoc (.inductive I)).get .here).block.sortType .here
      (toSortIdx b.types.length syn.registry.length t') Level.param
      (fun p : Fin bev.fe.np => .var ⟨p.val, by omega⟩)
      (fun i => (indices₀ (i.cast hidx_cast)).map (.step .refl)) =
      NestedTarget.sortExpr (nestedStates P b syn bev) f.val arity tgt_syn indices₀ := by
    have h1 := sortType_eq_nestedTarget_sortExpr_cv bev f.val arity tgt_syn indices₀
    dsimp only at h1
    have hgo : ∀ (t1 t2 : Sum (Fin b.types.length) (Fin syn.registry.length)) (ht : t1 = t2)
        (is : Fin (NestedTarget.nindices (nestedStates P b syn bev) t2) → Expr P.ζ syn.universes.length (bev.fe.np + f.val + arity))
        (hc : (blockSig P b syn bev).allNindices t1 = NestedTarget.nindices (nestedStates P b syn bev) t2),
        ((P.E.snoc (.inductive I)).get .here).block.sortType .here t1 Level.param
          (fun p : Fin bev.fe.np => .var ⟨p.val, by omega⟩) (fun i => (is (i.cast hc)).map (.step .refl)) =
        NestedTarget.sortExpr (nestedStates P b syn bev) f.val arity t2 is := by
      intro t1 t2 ht is hc; subst ht
      exact sortType_eq_nestedTarget_sortExpr_cv bev f.val arity t1 is
    exact hgo (toSortIdx b.types.length syn.registry.length t') tgt_syn htoSort indices₀ hidx_cast
  dsimp only at hbeta
  rw [hsort_eq] at hbeta
  -- Lift `hbeta` across `Ctx.pi ... (tele.map (.step .refl))`!
  have htele_sorts : ∀ k : Fin arity, ∃ u,
      DefeqNoRec P.E I
        (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt) ++ (tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).take k.val (Nat.le_of_lt k.isLt))
        ((tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).proj k)
        ((tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).proj k) (.sort u) := by
    intro k
    obtain ⟨u_k, hk_def⟩ := ctxWF_tele_proj_sort_cv hΓ_b k
    have hk_nr := primMap_defeq P b syn bev (unfoldDefAux_defeq hlay hk_def)
    have hctx_k : primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev (Γ_def ++ Δ_b.take k.val (Nat.le_of_lt k.isLt))) =
        st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt) ++ (tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).take k.val (Nat.le_of_lt k.isLt) := by
      dsimp only [Δ_b]
      rw [unfoldDefAuxCtx_append_cv, primMapCtx_append_cv, defAuxOrdCtx_to_ctorOrdCtx,
        ctx_map_take_cv, primMap_unfoldDefAux_baseCtx_cv, ← ctx_map_take_cv]
      rfl
    have hproj_k : primMap P b syn bev (unfoldDefAux P b syn bev (Δ_b.proj k)) =
        (tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).proj k := by
      dsimp only [Δ_b]
      rw [ctx_map_proj_cv, ctx_map_proj_cv, primMap_unfoldDefAux_base_cv]
    rw [hctx_k, hproj_k] at hk_nr
    exact ⟨u_k, hk_nr⟩
  have hconv_final : TypeEqNoRec P.E I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
      (st.substParams (((P.E.get e.η).block.ctors e.sort c).ordinary f).type)
      (Ctx.pi (NestedTarget.sortExpr (nestedStates P b syn bev) f.val arity tgt_syn indices₀)
        (tele.map (.step .refl))) :=
    hnoRec1.trans (ctx_pi_typeEq_noRec_cv htele_sorts (.single ⟨I.level, hbeta⟩))
  -- 8. Prove `teleAvoids` and `teleSmall`, and pack `NestedPosField`!
  have hteleAvoids : TeleAvoidsChild (ι := ι) (auxIsChild P b syn bev a c) f.val (Nat.le_of_lt f.isLt) tele := by
    intro k
    dsimp only [tele]
    rw [ctx_renameN_proj_cv]
    refine Expr.avoidsVar_rename (ι_ren.liftN k.val) (fun v => ?_) (Δ_col.proj k)
    exact ordToDefAuxRen_avoids hlay bev hprov a c f.val (Nat.le_of_lt f.isLt) k.val v
  let pf : NestedPosField (E₀ := P.E) (I := I) (nestedStates P b syn bev) st c
      (auxIsChild P b syn bev a c) f :=
    { arity := arity
      tele := tele
      teleAvoids := hteleAvoids
      target := tgt_syn
      indices := indices₀
      conv := hconv_final
      teleSmall := aux_ordChild_teleSmall hlay a c f his arity tele tgt_syn indices₀ hconv_final }
  refine ⟨pf, ?_, ?_⟩
  · intro s' idx hEq; rw [hsynRec] at hEq; cases hEq; rfl
  · intro a' idx hEq; rw [hsynRec] at hEq; cases hEq; rfl

/-! ### 4. Return indices (`aux_targetNoHere`, `ctor-valid.md` §2.4) -/

private theorem openTerm_apps_append_cv {Hd : Type} (f : OpenTermH Hd) (xs ys : List (OpenTermH Hd)) :
    (f.apps xs).apps ys = f.apps (xs ++ ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x rest ih => exact ih (.app f x)

private theorem openTerm_spine_apps_cv {Hd : Type} : ∀ t : OpenTermH Hd, t.spine.1.apps t.spine.2 = t
  | .app f a => by
    simp only [OpenTermH.spine]
    rw [← openTerm_apps_append_cv]
    change (f.spine.1.apps f.spine.2).app a = .app f a
    rw [openTerm_spine_apps_cv f]
  | .bound _ | .free _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .strLit _ => rfl

/-- Spine inversion for `PartialRepl` when the source has a `.name` head and the target has a
`.priv a` head: `PartialRepl.hit` must fire at entry `a` and the trailing arguments are pairwise
`PartialRepl`-related. -/
private theorem partialRepl_spine_priv_inv_cv {P : List OpenBinderT} {lsB : List ULevel}
    {reg : Registry} {s b : OpenTerm} (hpr : PartialRepl P lsB reg s b)
    {n : Name} {us : List ULevel} {args_s : List OpenTerm}
    {a : Fin reg.length} {lsB' : List ULevel} {args_b : List OpenTerm}
    (hs : s.spine = (.const (.name n) us, args_s))
    (hb : b.spine = (.const (.priv a.val) lsB', args_b)) :
    ∃ rest_s rest_b,
      args_s = reg[a].key.abstractedParams.map (dexprOpenAt P) ++ rest_s ∧
      args_b = OpenTermH.vars P ++ rest_b ∧
      List.Forall₂ (PartialRepl P lsB reg) rest_s rest_b :=
  match hpr with
  | @PartialRepl.hit _ _ _ a₀ rest_s rest_b hF => by
    rw [openTerm_apps_spine_cv] at hs hb
    simp only [OpenTermH.spine, List.nil_append, Prod.mk.injEq, OpenTermH.const.injEq,
      SessionHead.priv.injEq] at hs hb
    obtain ⟨⟨_, _⟩, hargsS⟩ := hs
    obtain ⟨⟨haEq, _⟩, hargsB⟩ := hb
    have ha : a₀ = a := Fin.ext haEq
    subst ha
    exact ⟨rest_s, rest_b, hargsS.symm, hargsB.symm, hF⟩
  | @PartialRepl.app _ _ _ f f' x x' hf hx => by
    simp only [OpenTermH.spine] at hs hb
    cases hsf : f.spine with
    | mk hds as =>
      cases hbf : f'.spine with
      | mk hdb ab =>
        rw [hsf] at hs; rw [hbf] at hb
        simp only [Prod.mk.injEq] at hs hb
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨rest_s, rest_b, h1, h2, hF⟩ := partialRepl_spine_priv_inv_cv hf hsf hbf
        refine ⟨rest_s ++ [x], rest_b ++ [x'], ?_, ?_, forall₂_append_cv2 hF (.cons hx .nil)⟩
        · rw [h1, List.append_assoc]
        · rw [h2, List.append_assoc]
  | .const => by
    simp only [OpenTermH.spine, Prod.mk.injEq] at hs hb
    rw [hs.1] at hb; cases hb.1
  | .bound | .free | .sort | .natLit | .strLit | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ => by
    simp [OpenTermH.spine] at hs

/-- Return-index typing in both `expEnv` and `P.E[ordCtx]` for any member `j` and constructor `cExp`. -/
private theorem ctorEv_is_typed_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn) (j : Fin (b.types.length + syn.registry.length))
    (cExp : Fin (ctorsOfT syn.outss j.val)) (i : Fin (bev.fe.nidx j)) :
    let ev := bev.ctor j cExp
    (∃ T_exp, bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢
      ev.is i : T_exp) ∧
    (∃ T_col, P.E[ordCtx P ev ev.nf le_rfl] ⊢ collapseExpr P ev ev.nf le_rfl (ev.is i) : T_col) := by
  intro ev
  let Γ_full := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ
  have hΓfull_exp : bev.fe.expEnv[Γ_full] ⊢ ok := by
    have h := ev.ctxWF_prefix ev.nf (Nat.le_refl _)
    rwa [teleTake_full] at h
  have hΓfull_wf : bev.fe.teleEnv[Γ_full] ⊢ ok := bev.fe.exp_to_tele_ctxWF hΓfull_exp
  have hty_pi : bev.fe.teleEnv[.nil] ⊢
      Γ_full.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) j).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) : .sort ev.uTy :=
    bev.fe.exp_to_tele ev.ty_conv.right
  obtain ⟨uBody, hBody⟩ := pi_body_sort (Γ := .nil) hty_pi
  have hBody' : bev.fe.teleEnv[Γ_full] ⊢
      (famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) j).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is) : .sort uBody := by
    simpa [Tele.nil_append] using hBody
  obtain ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓfull_wf j
    (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is hBody'
  have hArgs_exp := hArgs_tele (Fin.natAdd bev.fe.np i)
  have hAppR : Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is (Fin.natAdd bev.fe.np i) =
      ev.is i := Fin.append_right _ _ i
  rw [hAppR] at hArgs_exp
  have hσ := (collapseSubst_wf P ev ev.nf (Nat.le_refl _)).2
  rw [teleTake_full] at hσ
  have hCol := (axInst_sound (formerCollapseInst P bev.fe) hArgs_exp).substitution hσ
  exact ⟨⟨_, bev.fe.tele_to_exp hArgs_exp⟩, ⟨_, hCol⟩⟩

/-- Return-index analogue of `installed_ord_reads_P_cv`: lift container `K`'s return-index reading
from `inst.bev` to `P.E`, aligning `ordCtx` with `params ++ ordinaryTeleAux nOrd` and the collapsed
expression with `((P.E.get e.η).block.ctors e.sort c).targetIndices i`. -/
private theorem installed_ret_reads_P_cv {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (inst : Installed P (bev.entry a).η)
    (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (i : Fin ((bev.entry a).J.nindices (bev.entry a).sort)) :
    let e := bev.entry a
    let s_K : Fin inst.b.types.length := e.sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
    let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst e.sort)
    let c_K_out : Fin (ctorsOfT inst.syn.outss s_K.val) := c_K.cast (inst.bev.dims_prim_ctors s_K)
    let jK := Fin.castAdd inst.syn.registry.length s_K
    let fields_K := inst.syn.fields jK c_K_out
    let nOrd := (e.J.ctors e.sort c).nfields
    ∃ (hkl : inst.syn.universes.length = e.J.nlevels)
      (hordLen : (ordIdsBefore inst.bev jK c_K_out fields_K.length).length = nOrd)
      (retIdx_K : List OpenTerm)
      (hiK : i.val < retIdx_K.length),
      let ordIds_K := ordIdsBefore inst.bev jK c_K_out fields_K.length
      (inst.syn.ret jK c_K_out).spine =
        (.const (.name (inst.b.types[s_K]).sig.name) (inst.syn.universes.map .param),
          OpenTermH.vars inst.syn.P ++ retIdx_K) ∧
      (∀ q : Fin nOrd, ∃ hq_lt : (wr bev a c q).val < fields_K.length,
        ordIds_K[q.val]'(by dsimp [ordIds_K]; omega) = (fields_K[(wr bev a c q).val]'hq_lt).1) ∧
      (inst.syn.P.map Prod.fst ++ ordIds_K).Nodup ∧
      (retIdx_K[i.val]'hiK).ClosedAt 0 ∧
      ScopedT (inst.syn.P.map Prod.fst ++ ordIds_K) (retIdx_K[i.val]'hiK) ∧
      OpenTerm.NoPriv (retIdx_K[i.val]'hiK) ∧
      Reads P.E .all P.ρ inst.syn.universes inst.bev.universes_nodup
        (LocalTele.ofCtx (hkl ▸ ((P.E.get e.η).block.params ++
          ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux nOrd le_rfl)))
        (localMapT (inst.syn.P.map Prod.fst ++ ordIds_K) (e.J.nparams + nOrd))
        (OpenTerm.close bev.priv (retIdx_K[i.val]'hiK))
        (hkl ▸ ((P.E.get e.η).block.ctors e.sort c).targetIndices i) ∧
      (∃ T_i, P.E[hkl ▸ ((P.E.get e.η).block.params ++
        ((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux nOrd le_rfl)] ⊢
        (hkl ▸ ((P.E.get e.η).block.ctors e.sort c).targetIndices i) : T_i) := by
  rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
  have hgo : ∀ {ι : IndSig} (hJ : blockSig P₀ bK synK bevK = ι)
      (η : Head P.ζ (.inductive ι)) (hη : hJ ▸ (Head.here.map extK.sigs) = η)
      (dec : IndBlockDecor P.E η) (hdec : P.ρ.indDecor η = some dec)
      (s : Fin ι.nsorts) (c' : Fin (ι.nctors s)) (i' : Fin (ι.nindices s)),
      let s_K : Fin bK.types.length := s.cast (congrArg IndSig.nsorts hJ.symm)
      let c_K : Fin (bK.types[s_K]).ctors.length := c'.cast (by subst hJ; rfl)
      let c_K_out : Fin (ctorsOfT synK.outss s_K.val) := c_K.cast (bevK.dims_prim_ctors s_K)
      let jK := Fin.castAdd synK.registry.length s_K
      let fields_K := synK.fields jK c_K_out
      let nOrd := (ι.ctors s c').nfields
      let wrFn := fun (q : Fin nOrd) =>
        ((dec.ctorPerm (.inl s) c').toLean ⟨q.val, by
          dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val
      ∃ (hkl : synK.universes.length = ι.nlevels)
        (hordLen : (ordIdsBefore bevK jK c_K_out fields_K.length).length = nOrd)
        (retIdx_K : List OpenTerm)
        (hiK : i'.val < retIdx_K.length),
        let ordIds_K := ordIdsBefore bevK jK c_K_out fields_K.length
        (synK.ret jK c_K_out).spine =
          (.const (.name (bK.types[s_K]).sig.name) (synK.universes.map .param),
            OpenTermH.vars synK.P ++ retIdx_K) ∧
        (∀ q : Fin nOrd, ∃ hq_lt : wrFn q < fields_K.length,
          ordIds_K[q.val]'(by dsimp [ordIds_K]; omega) = (fields_K[wrFn q]'hq_lt).1) ∧
        (synK.P.map Prod.fst ++ ordIds_K).Nodup ∧
        (retIdx_K[i'.val]'hiK).ClosedAt 0 ∧
        ScopedT (synK.P.map Prod.fst ++ ordIds_K) (retIdx_K[i'.val]'hiK) ∧
        OpenTerm.NoPriv (retIdx_K[i'.val]'hiK) ∧
        Reads P.E .all P.ρ synK.universes bevK.universes_nodup
          (LocalTele.ofCtx (hkl ▸ ((P.E.get η).block.params ++
            ((P.E.get η).block.ctors s c').ordinaryTeleAux nOrd le_rfl)))
          (localMapT (synK.P.map Prod.fst ++ ordIds_K) (ι.nparams + nOrd))
          (OpenTerm.close bev.priv (retIdx_K[i'.val]'hiK))
          (hkl ▸ ((P.E.get η).block.ctors s c').targetIndices i') ∧
        (∃ T_i, P.E[hkl ▸ ((P.E.get η).block.params ++
          ((P.E.get η).block.ctors s c').ordinaryTeleAux nOrd le_rfl)] ⊢
          (hkl ▸ ((P.E.get η).block.ctors s c').targetIndices i') : T_i) := by
    intro ι hJ η hη dec hdec s c' i'
    subst hJ; subst hη
    have hdec1 := rolesK.indDecor_mono .here (blockDecor P₀ bK synK bevK) rfl
    rw [hdec] at hdec1; cases hdec1
    dsimp only
    let jK := Fin.castAdd synK.registry.length s
    let c_K_out := c'.cast (bevK.dims_prim_ctors s)
    let evK := bevK.ctor jK c_K_out
    let fields_K := synK.fields jK c_K_out
    have hnfEq : fields_K.length = evK.nf := (bevK.dims_ctor jK c_K_out).symm
    have hordFull : evK.ordBefore evK.nf = evK.ordFields := evK.ordBefore_full
    have hordLen : (evK.ordBefore evK.nf).length = evK.ordFields.length := congrArg List.length hordFull
    have hordIdsLen : (ordIdsBefore bevK jK c_K_out fields_K.length).length = evK.ordFields.length := by
      simp only [ordIdsBefore, List.length_map, hnfEq]; exact hordLen
    have hretLay := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out
    obtain ⟨hdK, retIdx_K, hhdK, hretSpK, hretLenK, hretCleanK⟩ := hretLay
    have hhdName : hdK = .name (bK.types[s]).sig.name := by
      simp only [memberHeadT, jK, Fin.val_castAdd, s.isLt, ↓reduceDIte, Option.some.injEq] at hhdK
      exact hhdK.symm
    subst hhdName
    have hordIds_eq : ordIdsBefore bevK jK c_K_out fields_K.length = ordIdsBefore bevK jK c_K_out evK.nf :=
      congrArg (ordIdsBefore bevK jK c_K_out) hnfEq
    have hdropEq : (synK.ret jK c_K_out).spine.2.drop bK.params = retIdx_K := by
      rw [hretSpK]
      have hPLenK : (OpenTermH.vars synK.P).length = bK.params := by
        simp only [OpenTermH.vars, List.length_map]
        exact layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [hPLenK]
    have hretRdK := bevK.reads.2.2.2.1 jK c_K_out i'
    obtain ⟨hi_drop, hr_isK⟩ := hretRdK
    have hiK : i'.val < retIdx_K.length := by rwa [hdropEq] at hi_drop
    refine ⟨rfl, hordIdsLen, retIdx_K, hiK, hretSpK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      have hwr_q : (((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨q.val, by
          dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]
          have := q.isLt; omega⟩).val = (evK.ordFields[q.val]'q.isLt).val := by
        change ((evK.stablePerm).toLean ⟨q.val, _⟩).val = (evK.ordFields[q.val]'q.isLt).val
        dsimp only [CtorEv.stablePerm]
        rw [dite_eq_left q.isLt]; rfl
      have hq_lt : (evK.ordFields[q.val]'q.isLt).val < fields_K.length := by
        rw [hnfEq]; exact (evK.ordFields[q.val]'q.isLt).isLt
      refine ⟨by rw [hwr_q]; exact hq_lt, ?_⟩
      have hq_ob : q.val < (evK.ordBefore evK.nf).length := by rw [hordLen]; exact q.isLt
      have hq_lt' : q.val < (ordIdsBefore bevK jK c_K_out fields_K.length).length := by
        rw [hordIdsLen]; exact q.isLt
      change (ordIdsBefore bevK jK c_K_out fields_K.length)[q.val]'hq_lt' =
        (fields_K[(((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨q.val, _⟩).val]'
          (by rw [hwr_q]; exact hq_lt)).1
      trans (ordIdsBefore bevK jK c_K_out evK.nf)[q.val]'(by simp only [ordIdsBefore, List.length_map]; exact hq_ob)
      · simp only [hordIds_eq]
      · simp only [ordIdsBefore, List.getElem_map]
        have hveq : ((evK.ordBefore evK.nf)[q.val]'hq_ob).val = (evK.ordFields[q.val]'q.isLt).val := by
          have hget : (evK.ordBefore evK.nf)[q.val]? = evK.ordFields[q.val]? := by rw [hordFull]
          rw [List.getElem?_eq_getElem hq_ob, List.getElem?_eq_getElem q.isLt] at hget
          exact congrArg Fin.val (Option.some.inj hget)
        have hgetEq := congrArg (fun idx => (fields_K[idx]?).map Prod.fst) (hveq.trans hwr_q.symm)
        have h1' : ((evK.ordBefore evK.nf)[q.val]'hq_ob).val < fields_K.length := by
          rw [hnfEq]; exact ((evK.ordBefore evK.nf)[q.val]'hq_ob).isLt
        rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem (by rw [hwr_q]; exact hq_lt)] at hgetEq
        have hfin : (fields_K[((evK.ordBefore evK.nf)[q.val]'hq_ob).val]'h1').1 =
            (fields_K[(((blockDecor P₀ bK synK bevK).map extK |>.ctorPerm (.inl s) c').toLean ⟨q.val, _⟩).val]'
              (by rw [hwr_q]; exact hq_lt)).1 := by
          simpa only [Option.map_some, Option.some.injEq] using hgetEq
        exact hfin
    · have hopenK := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out
      have hnd_allK : (synK.P.map Prod.fst ++ fields_K.map Prod.fst).Nodup := hopenK.2.2.2.2.1
      have hnd_take : (synK.P.map Prod.fst ++ (fields_K.take evK.nf).map Prod.fst).Nodup := by
        rw [← hnfEq, List.take_length]; exact hnd_allK
      have h := ordIdsBefore_nodup_cv (bev := bevK) (j := jK) (cExp := c_K_out) (m := evK.nf)
        (extraIds := []) le_rfl (by simpa using hnd_take)
      change (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out fields_K.length).Nodup
      rw [hordIds_eq]; simpa using h
    all_goals
      have hopenK := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out
      have hretCl : (synK.ret jK c_K_out).ClosedAt 0 := hopenK.2.2.2.2.2.2.2
      have hri_cl : (retIdx_K[i'.val]'hiK).ClosedAt 0 := by
        have hsp_eq := openTerm_spine_apps_cv (synK.ret jK c_K_out)
        rw [hretSpK] at hsp_eq
        rw [← hsp_eq, closedAt_apps_iff_cv] at hretCl
        exact hretCl.2 _ (List.mem_append_right _ (List.getElem_mem hiK))
      have hri_clean := hretCleanK _ (List.getElem_mem hiK)
      have hri_avPriv : (retIdx_K[i'.val]'hiK).AvoidsPriv bevK.priv := by
        have havPrivK := syn_ctor_avoidsPriv P₀ bK synK bevK layoutK jK c_K_out
        have hretAv := havPrivK.2.2.1
        have hsp_eq := openTerm_spine_apps_cv (synK.ret jK c_K_out)
        rw [hretSpK] at hsp_eq
        rw [← hsp_eq, avoidsPriv_apps_iff_cv] at hretAv
        exact hretAv.2 _ (List.mem_append_right _ (List.getElem_mem hiK))
      have hr_isK' : Reads bevK.fe.expEnv .all
          (expAxRoles P₀ bevK.fe bevK.primNames_nodup bevK.priv bevK.priv_inj bevK.priv_fresh bevK.names_fresh)
          synK.universes bevK.universes_nodup
          (LocalTele.ofCtx (bevK.fe.paramsUp (bK.types.length + synK.registry.length) ++
            teleTake evK.Φ evK.nf le_rfl ++
            (Tele.nil : Ctx (famAxSigs P₀.ζ synK.universes.length (bK.types.length + synK.registry.length))
              synK.universes.length (bevK.fe.np + evK.nf) (bevK.fe.np + evK.nf + 0))))
          (localMapT (synK.P.map Prod.fst ++ (fields_K.take evK.nf).map Prod.fst ++ []) (bevK.fe.np + evK.nf + 0))
          (OpenTerm.close bevK.priv (retIdx_K[i'.val]'hiK)) (evK.is i') := by
        have htermEq : ((synK.ret jK c_K_out).spine.2.drop bK.params)[i'.val]'hi_drop = retIdx_K[i'.val]'hiK := by
          have h1 : ((synK.ret jK c_K_out).spine.2.drop bK.params)[i'.val]? = retIdx_K[i'.val]? := by
            rw [hdropEq]
          rw [List.getElem?_eq_getElem hi_drop, List.getElem?_eq_getElem hiK] at h1
          exact Option.some.inj h1
        rw [← htermEq]
        have htakeF : fields_K.take evK.nf = fields_K := by rw [← hnfEq, List.take_length]
        simpa [htakeF, teleTake_full] using hr_isK.1
      obtain ⟨⟨T_exp, hty_exp⟩, ⟨T_col, hty_col⟩⟩ := ctorEv_is_typed_cv bevK jK c_K_out i'
      have hnd_allK : (synK.P.map Prod.fst ++ fields_K.map Prod.fst).Nodup := hopenK.2.2.2.2.1
      have hnd_take : (synK.P.map Prod.fst ++ (fields_K.take evK.nf).map Prod.fst).Nodup := by
        rw [← hnfEq, List.take_length]; exact hnd_allK
      have hcol := reads_collapse_ord layoutK bevK jK c_K_out evK.nf le_rfl
        (k := 0) (Δ := Tele.nil) (extraIds := []) .nil rfl (by simpa using hnd_take)
        hri_cl hri_avPriv hri_clean.1
        (fun x hx => by
          have hrecEq : recIdsBeforeT fields_K (synK.exits jK c_K_out) evK.nf =
              recIdsBeforeT fields_K (synK.exits jK c_K_out) fields_K.length := by rw [hnfEq]
          rw [hrecEq] at hx; exact hri_clean.2 x hx)
        hr_isK' (by rw [show teleTake (bevK.ctor jK c_K_out).Φ evK.nf le_rfl = evK.Φ from teleTake_full evK.Φ]; exact hty_exp)
      have hnoPriv_ri : OpenTerm.NoPriv (retIdx_K[i'.val]'hiK) :=
        noPriv_of_reads_P_cv (fun a' => coord_none_of_not_mem_rows P₀ (bevK.priv_fresh a').1) hcol
      have hcol_sc : ScopedT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out fields_K.length) (retIdx_K[i'.val]'hiK) := by
        have h := reads_scopedT_cv (by simpa using hcol)
        rw [hordIds_eq]; exact h
    · exact hri_cl
    · exact hcol_sc
    · exact hnoPriv_ri
    · have hcol_lift : Reads P.E .all P.ρ synK.universes bevK.universes_nodup
          (LocalTele.ofCtx (((ordCtx P₀ evK evK.nf le_rfl).map (.step .refl)).map extK.sigs))
          (localMapT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out evK.nf)
            (bevK.fe.np + (evK.ordBefore evK.nf).length))
          (OpenTerm.close bev.priv (retIdx_K[i'.val]'hiK))
          (((collapseExpr P₀ evK evK.nf le_rfl (evK.is i')).map (.step .refl)).map extK.sigs) := by
        have h1 := Reads.map rolesK (Reads.map (blockRoles_extends P₀ bK synK bevK) (by simpa using hcol))
        rw [localTeleMap_ofCtx_cv, localTeleMap_ofCtx_cv,
          openTerm_close_eq_of_noPriv (priv₁ := bevK.priv) (priv₂ := bev.priv) hnoPriv_ri] at h1
        exact h1
      have hblk : (P.E.get (Head.here.map extK.sigs)).block =
          ((blockOf P₀ bK synK bevK).map (.step .refl)).map extK.sigs := by
        rw [Env.get_map extK Head.here]; rfl
      have hordCtxEq : ordCtx P₀ evK evK.nf le_rfl =
          ((blockOf P₀ bK synK bevK).params ++
            ((blockOf P₀ bK synK bevK).ctors s c').ordinaryTeleAux evK.ordFields.length le_rfl).castEnd
            (congrArg (bevK.fe.np + ·) hordLen.symm) := by
        rw [ordCtx_eq_ordinaryTeleAux P₀ bK synK bevK s c' evK.nf le_rfl]
        have hgoT : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂) (h1 : k₁ ≤ evK.ordFields.length) (h2 : k₂ ≤ evK.ordFields.length),
            (blockOf P₀ bK synK bevK).params ++ ((blockOf P₀ bK synK bevK).ctors s c').ordinaryTeleAux k₁ h1 =
            ((blockOf P₀ bK synK bevK).params ++ ((blockOf P₀ bK synK bevK).ctors s c').ordinaryTeleAux k₂ h2).castEnd
              (congrArg (bevK.fe.np + ·) hk.symm) := by
          intro k₁ k₂ hk h1 h2; subst hk; rfl
        exact hgoT hordLen _ _
      have hordCtxMap : ((ordCtx P₀ evK evK.nf le_rfl).map (.step .refl)).map extK.sigs =
          ((P.E.get (Head.here.map extK.sigs)).block.params ++
            ((P.E.get (Head.here.map extK.sigs)).block.ctors s c').ordinaryTeleAux evK.ordFields.length le_rfl).castEnd
            (congrArg (bevK.fe.np + ·) hordLen.symm) := by
        rw [hordCtxEq, hblk]
        have hcastMap : ∀ {ζ₁ ζ₂ : Sigs} {ℓ a b₁ b₂ : Nat} (pre : Sigs.Prefix ζ₁ ζ₂) (h : b₁ = b₂)
            (G : Ctx ζ₁ ℓ a b₁), Ctx.map pre (G.castEnd h) = (Ctx.map pre G).castEnd h := by
          intro _ _ _ _ _ _ _ h _; subst h; rfl
        rw [hcastMap, hcastMap, Ctx.map_append, Ctx.map_append]
        simp only [Inductive.map, Ctor.map, Ctor.ordinaryTeleAux_map]
      have hcast_rd : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (Γ : Ctx P.ζ synK.universes.length 0 m₂) (Γ₁ : Ctx P.ζ synK.universes.length 0 m₁)
          (hΓeq : Γ₁ = Γ.castEnd hm.symm)
          (e₀ : Expr P.ζ synK.universes.length m₁) (xs : List Nat) (t : Term),
          Reads P.E .all P.ρ synK.universes bevK.universes_nodup (.ofCtx Γ₁) (localMapT xs m₁) t e₀ →
          Reads P.E .all P.ρ synK.universes bevK.universes_nodup (.ofCtx Γ) (localMapT xs m₂) t (e₀.rename (Fin.cast hm)) := by
        intro m₁ m₂ hm Γ Γ₁ hΓeq e₀ xs t hr; subst hm; subst hΓeq
        have hid : (Fin.cast (rfl : m₁ = m₁) : Ren m₁ m₁) = Ren.id := rfl
        rw [hid, Expr.rename_id]; exact hr
      have hr_fin := hcast_rd (congrArg (bevK.fe.np + ·) hordLen) _ _ hordCtxMap _ _ _ hcol_lift
      have heq_ret : ((((collapseExpr P₀ evK evK.nf le_rfl (evK.is i')).map (.step .refl)).map extK.sigs).rename
          (Fin.cast (congrArg (bevK.fe.np + ·) hordLen))) =
          ((P.E.get (Head.here.map extK.sigs)).block.ctors s c').targetIndices i' := by
        rw [hblk]
        simp only [Inductive.map, Ctor.map, blockOf, Expr.map_rename]
        rfl
      rw [heq_ret] at hr_fin
      change Reads P.E .all P.ρ synK.universes bevK.universes_nodup _
        (localMapT (synK.P.map Prod.fst ++ ordIdsBefore bevK jK c_K_out fields_K.length) _) _ _
      rw [hordIds_eq]; exact hr_fin
    · have hB := P.wf.inductiveWF (Head.here.map extK.sigs)
      exact ⟨_, (hB.targetIndices s c') i'⟩
  exact hgo sig_eq (bev.entry a).η head_eqK (bev.entryDecor a) (bev.entryDecor_eq a) (bev.entry a).sort c i

/-- Return-index reflection (`ctor-valid.md` §2.4, `NestedCtorValid.targetNoHere`):
every return index of container constructor `(a, c)` converts in `E₀.snoc (.inductive I)` (noRec)
to a predecessor-scoped expression `ti₀.map (.step .refl)`. -/
theorem aux_targetNoHere {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (i : Fin ((bev.entry a).J.nindices (bev.entry a).sort)) :
    let e := bev.entry a
    let I := blockOf P b syn bev
    let ι := blockSig P b syn bev
    let st := nestedStates P b syn bev a
    let nOrd := (e.J.ctors e.sort c).nfields
    ∃ (ti₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd))
      (T : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + nOrd)),
      DefeqNoRec P.E I (st.ctorOrdCtx c nOrd le_rfl)
        (st.substParams (((P.E.get e.η).block.ctors e.sort c).targetIndices i))
        (ti₀.map (.step .refl)) T := by
  dsimp only
  let e := bev.entry a
  let I := blockOf P b syn bev
  let ι := blockSig P b syn bev
  let st := nestedStates P b syn bev a
  let nOrd := (e.J.ctors e.sort c).nfields
  let j := Fin.natAdd b.types.length a
  let c_aux := c.cast (bev.dims_aux_ctors a)
  let ev := bev.ctor j c_aux
  let fields_b := syn.fields j c_aux
  let Γ_def := defAuxOrdCtx P b syn bev a c nOrd le_rfl
  let ordIds := syn.P.map Prod.fst ++ ordIdsOfEntry bev a c nOrd le_rfl
  obtain ⟨inst⟩ := hprov e.η (auxEntry_not_seed P b syn bev a)
  let key := (syn.registry[a]).key
  let N := inst.b.types.map (·.sig.name)
  let us := key.rawLevels.map ULevel.ofRaw
  let ps := key.abstractedParams.map (dexprOpenAt syn.P)
  let s_K : Fin inst.b.types.length := e.sort.cast (congrArg IndSig.nsorts inst.sig_eq.symm)
  let c_K : Fin (inst.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq inst e.sort)
  let c_K_out : Fin (ctorsOfT inst.syn.outss s_K.val) := c_K.cast (inst.bev.dims_prim_ctors s_K)
  let jK := Fin.castAdd inst.syn.registry.length s_K
  let fields_K := inst.syn.fields jK c_K_out
  let P_K := inst.syn.P.map Prod.fst
  -- 1. Container return-index reading in `P.E`
  obtain ⟨hkl, hordLen, retIdx_K, hi_ltK, hretSpK, hordGetK, hnd_ordK, hri_clK, hri_scK, hri_noPK, hRd_K, ⟨T_K, hTy_K⟩⟩ :=
    installed_ret_reads_P_cv bev a inst c i
  let ordIds_K := ordIdsBefore inst.bev jK c_K_out fields_K.length
  let extra_K := fields_K.map Prod.fst
  let extra_b := fields_b.map Prod.fst
  have hopenK := inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jK c_K_out
  have hnd_allK : (P_K ++ extra_K).Nodup := hopenK.2.2.2.2.1
  have hnd_extraK : extra_K.Nodup := (List.nodup_append.mp hnd_allK).2.1
  -- Build `θ` and `fl`
  let θ : Nat → Option OpenTerm := fun x => (P_K.idxOf? x).bind (ps[·]?)
  let fl : Nat → Nat := fun x =>
    match extra_K.idxOf? x with
    | some k => extra_b[k]?.getD x
    | none => x
  have hnd_PK : P_K.Nodup := (List.nodup_append.mp hnd_allK).1
  have hlenPK : P_K.length = e.J.nparams := by
    have h1 : P_K.length = inst.b.params := by
      simpa [P_K, List.length_map] using inst.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : e.J.nparams = inst.b.params := by
      have hsig := congrArg IndSig.nparams inst.sig_eq
      have hnp := inst.bev.np_eq
      change (blockSig _ _ _ _).nparams = e.J.nparams at hsig
      dsimp only [blockSig] at hsig
      omega
    omega
  have hlenPs : ps.length = e.J.nparams := by
    simpa [ps, key, List.length_map] using (bev.reads.2.2.2.2.2.1 a).2.2.1
  have hθ_P : ∀ q (hq1 : q < P_K.length) (hq2 : q < ps.length), θ (P_K[q]'hq1) = some (ps[q]'hq2) := by
    intro q hq1 hq2
    simp only [θ, list_idxOf?_eq_of_nodup_getElem_cv hnd_PK hq1, Option.bind_some,
      List.getElem?_eq_getElem hq2]
  have hθ_none_ex : ∀ x ∈ extra_K, θ x = none := by
    intro x hx
    have hnot : x ∉ P_K := fun hm => (List.nodup_append.mp hnd_allK).2.2 x hm x hx rfl
    simp only [θ, List.idxOf?_eq_none_iff.mpr hnot, Option.bind_none]
  have hfl_ex : ∀ q (hq1 : q < extra_K.length) (hq2 : q < extra_b.length), fl (extra_K[q]'hq1) = extra_b[q]'hq2 := by
    intro q hq1 hq2
    simp only [fl, list_idxOf?_eq_of_nodup_getElem_cv hnd_extraK hq1, List.getElem?_eq_getElem hq2,
      Option.getD_some]
  have hordLen' : ordIds_K.length = nOrd := hordLen
  have hθ_none_ord : ∀ x ∈ ordIds_K, θ x = none := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hx
    have hq' : q < nOrd := by omega
    obtain ⟨hlt, hget⟩ := hordGetK ⟨q, hq'⟩
    rw [hget]
    exact hθ_none_ex _ (List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)
  have hfl_ord : ∀ q : Fin nOrd,
      fl (ordIds_K[q.val]'(by omega)) =
        (ordIdsOfEntry bev a c nOrd le_rfl)[q.val]'(by rw [ordIdsOfEntry_length]; exact q.isLt) := by
    intro q
    obtain ⟨hq_lt, hq_eq⟩ := hordGetK q
    have hlt_exK : (wr bev a c q).val < extra_K.length := by
      change (wr bev a c q).val < (fields_K.map Prod.fst).length
      rw [List.length_map]; exact hq_lt
    have hlt_exB : (wr bev a c q).val < extra_b.length := by
      change (wr bev a c q).val < (fields_b.map Prod.fst).length
      rw [List.length_map]; exact (wr bev a c q).isLt
    have hget_exK : extra_K[(wr bev a c q).val]'hlt_exK = (fields_K[(wr bev a c q).val]'hq_lt).1 := by
      simp [extra_K]
    rw [hq_eq, ← hget_exK, hfl_ex _ hlt_exK hlt_exB]
    simp only [extra_b, ordIdsOfEntry, List.getElem_map, List.getElem_finRange]
    rfl
  -- 2. Apply `specOrigin_init_ret` and match `retIdx_K[i]` against `idx_b[i]`!
  obtain ⟨specRet, _, hPR_ret, hSpec_ret⟩ := specOrigin_init_ret hlay bev a inst c θ fl hθ_P hθ_none_ex hfl_ex
  let r_0 := openAtDepth 0 (syn.P.map Prod.fst ++ extra_b) (dexprToOpen specRet)
  have hmemN : (inst.b.types[s_K]).sig.name ∈ N :=
    List.mem_map.mpr ⟨inst.b.types[s_K], List.getElem_mem s_K.isLt, rfl⟩
  have hretSpK' : (inst.syn.ret jK c_K_out).spine =
      (.const (.name (inst.b.types[s_K]).sig.name) (inst.syn.universes.map .param),
        P_K.map .free ++ retIdx_K) := by
    have hvars : OpenTermH.vars inst.syn.P = P_K.map .free := by
      simp [OpenTermH.vars, P_K, List.map_map, Function.comp_def]
    rw [← hvars]; exact hretSpK
  obtain ⟨rest_K', rest_s0, _, hargsK_eq, hr0_spine, hF_ret⟩ := SpecOrigin.head_occ hmemN hSpec_ret hretSpK'
  have hrest_K_eq : retIdx_K = rest_K' := List.append_cancel_left hargsK_eq
  subst hrest_K_eq
  -- Match against `syn.ret j c_aux`'s spine from `hlay`
  have hretLayB := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c_aux
  obtain ⟨hdB, idx_b, hhdB, hretSpB, hidxBLen, hidxBClean⟩ := hretLayB
  have hhdB_eq : hdB = .priv a.val := by
    simp only [memberHeadT, j, Fin.val_natAdd, show ¬ (b.types.length + a.val < b.types.length) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left, a.isLt, ↓reduceIte, Option.some.injEq] at hhdB
    exact hhdB.symm
  subst hhdB_eq
  obtain ⟨rest_s, rest_b, hargsS_eq, hargsB_eq, hF_pr⟩ :=
    partialRepl_spine_priv_inv_cv hPR_ret hr0_spine hretSpB
  have hrest_s_eq : rest_s0 = rest_s := List.append_cancel_left hargsS_eq
  have hrest_b_eq : idx_b = rest_b := List.append_cancel_left hargsB_eq
  rw [← hrest_s_eq, ← hrest_b_eq] at hF_pr
  have hi_ltS : i.val < rest_s0.length := by rw [← hF_ret.length_eq]; exact hi_ltK
  have hi_ltB : i.val < idx_b.length := by rw [← hF_pr.length_eq]; exact hi_ltS
  have hSpec_i := (List.forall₂_iff_get.mp hF_ret).2 i.val hi_ltK hi_ltS
  have hPR_i := (List.forall₂_iff_get.mp hF_pr).2 i.val hi_ltS hi_ltB
  have hs0_eq_b : rest_s0[i.val]'hi_ltS = idx_b[i.val]'hi_ltB :=
    PartialRepl.eq_of_no_priv hPR_i (by
      have hment := (hidxBClean _ (List.getElem_mem hi_ltB)).1
      have hsub : ∀ (hs₁ hs₂ : List SessionHead) (t : OpenTerm),
          OpenTerm.mentions (hs₁ ++ hs₂) t = false → OpenTerm.mentions hs₂ t = false := by
        intro hs₁ hs₂ t
        have hct : ∀ (hd : SessionHead), (hs₁ ++ hs₂).contains hd = false → hs₂.contains hd = false := by
          intro hd h
          cases h2 : hs₂.contains hd with
          | false => rfl
          | true =>
            have hmem : hd ∈ hs₁ ++ hs₂ := List.mem_append_right _ (List.contains_iff_mem.mp h2)
            rw [List.contains_iff_mem.mpr hmem] at h; cases h
        induction t with
        | bound _ | free _ | sort _ => intro _; rfl
        | natLit _ | strLit _ =>
          simp only [OpenTerm.mentions, List.any_eq_false]
          intro h n hn
          have h1 : (hs₁ ++ hs₂).contains (.name n) = false := Bool.eq_false_iff.mpr (h n hn)
          rw [hct (.name n) h1]; decide
        | const hd _ => exact hct hd
        | app f a ihf iha =>
          simp only [OpenTerm.mentions, Bool.or_eq_false_iff]
          exact fun ⟨hf, ha⟩ => ⟨ihf hf, iha ha⟩
        | lam t b iht ihb | pi t b iht ihb =>
          simp only [OpenTerm.mentions, Bool.or_eq_false_iff]
          exact fun ⟨ht, hb⟩ => ⟨iht ht, ihb hb⟩
        | letE t v b iht ihv ihb =>
          simp only [OpenTerm.mentions, Bool.or_eq_false_iff]
          exact fun ⟨⟨ht, hv⟩, hb⟩ => ⟨⟨iht ht, ihv hv⟩, ihb hb⟩
        | proj hd _ s ihs =>
          simp only [OpenTerm.mentions, Bool.or_eq_false_iff]
          exact fun ⟨h1, h2⟩ => ⟨hct hd h1, ihs h2⟩
      exact hsub _ _ _ hment)
  have husLen : us.length = inst.syn.universes.length := by
    have h1 := (bev.reads.2.2.2.2.2.1 a).2.1.1
    have h2 : inst.syn.universes.length = e.J.nlevels := hkl
    simpa [us, key] using h1.trans h2.symm
  have hlvl_i : OpenTermH.LvlMapEq
      (specOpen inst.syn.universes us θ fl (retIdx_K[i.val]'hi_ltK))
      (idx_b[i.val]'hi_ltB) := by
    rw [← hs0_eq_b]
    exact specOrigin_noPriv_lvlMapEq_specOpen inst.bev.universes_nodup husLen
      (hlenPK.trans hlenPs.symm) (fun q => hθ_P q.val q.isLt (by omega)) hSpec_i hri_noPK
  -- 3. Specialize `hRd_K` via `specOpen_reads_open` into `defAuxOrdCtx nOrd`
  have hnd_ordIds : ordIds.Nodup :=
    ordIdsOfEntry_sublist_take hlay bev hprov a c nOrd le_rfl
  have hordLen_b : (ordIdsOfEntry bev a c nOrd le_rfl).length = nOrd :=
    ordIdsOfEntry_length bev a c nOrd le_rfl
  have hΔK_wf : TeleWF P.E (fun _ => True) (P.E.get e.η).block.params
      (((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux nOrd le_rfl) :=
    ordinaryTeleAux_teleWF_cv e.η P.wf e.sort c nOrd le_rfl
  have hSpecRd := specOpen_reads_open hlay a inst.bev.universes_nodup hkl
    (by
      obtain ⟨_, ⟨husLen, husDen⟩, _⟩ := bev.reads.2.2.2.2.2.1 a
      have husLen' : (syn.registry[a]).key.rawLevels.length = e.J.nlevels := by
        simpa only [List.length_map] using husLen
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hkl]; exact husLen', fun q h1 h2 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
      have h := husDen (Fin.cast hkl ⟨q, by simp at h2; exact h2⟩)
      simpa only [List.getElem_map, Fin.val_cast] using h)
    hΔK_wf hri_clK hlenPK hordLen hordLen_b hri_scK hnd_ordK hnd_ordIds
    θ fl
    (fun q => by
      have h := hθ_P q.val (by rw [hlenPK]; exact q.isLt) (by rw [hlenPs]; exact q.isLt)
      simpa [ps, key, List.getElem_map] using h)
    hθ_none_ord hfl_ord hRd_K hTy_K
  -- 4. Collapse `bev`'s own return-index reading at `ev.nf = ordCut nOrd le_rfl`, lift to `defAuxEnv`, rename via `ordToDefAuxRen nOrd le_rfl`
  have hi_ev : i.val < bev.fe.nidx j := by rw [← e.nidx_eq]; exact i.isLt
  have hretRdB := bev.reads.2.2.2.1 j c_aux ⟨i.val, hi_ev⟩
  obtain ⟨hi_dropB, hr_isB⟩ := hretRdB
  have hdropEqB : (syn.ret j c_aux).spine.2.drop b.params = idx_b := by
    rw [hretSpB]
    have hPLenB : (OpenTermH.vars syn.P).length = b.params := by
      simp only [OpenTermH.vars, List.length_map]
      exact hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp [hPLenB]
  have hopenB := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c_aux
  have hidxB_cl : (idx_b[i.val]'hi_ltB).ClosedAt 0 := by
    have hretClB := hopenB.2.2.2.2.2.2.2
    have hsp_eq := openTerm_spine_apps_cv (syn.ret j c_aux)
    rw [hretSpB] at hsp_eq
    rw [← hsp_eq, closedAt_apps_iff_cv] at hretClB
    exact hretClB.2 _ (List.mem_append_right _ (List.getElem_mem hi_ltB))
  have hidxB_clean := hidxBClean _ (List.getElem_mem hi_ltB)
  have hnfB : fields_b.length = ev.nf := (bev.dims_ctor j c_aux).symm
  have hr_isB' : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalTele.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ ev.nf le_rfl ++
        (Tele.nil : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
          syn.universes.length (bev.fe.np + ev.nf) (bev.fe.np + ev.nf + 0))))
      (localMapT (syn.P.map Prod.fst ++ (fields_b.take ev.nf).map Prod.fst ++ []) (bev.fe.np + ev.nf + 0))
      (OpenTerm.close bev.priv (idx_b[i.val]'hi_ltB)) (ev.is ⟨i.val, hi_ev⟩) := by
    have htermEq : ((syn.ret j c_aux).spine.2.drop b.params)[i.val]'hi_dropB = idx_b[i.val]'hi_ltB := by
      have h1 : ((syn.ret j c_aux).spine.2.drop b.params)[i.val]? = idx_b[i.val]? := by rw [hdropEqB]
      rw [List.getElem?_eq_getElem hi_dropB, List.getElem?_eq_getElem hi_ltB] at h1
      exact Option.some.inj h1
    rw [← htermEq]
    have htakeF : fields_b.take ev.nf = fields_b := by rw [← hnfB, List.take_length]
    simpa [htakeF, teleTake_full] using hr_isB.1
  obtain ⟨⟨T_expB, hty_expB⟩, ⟨T_colB, hty_colB⟩⟩ := ctorEv_is_typed_cv bev j c_aux ⟨i.val, hi_ev⟩
  have hnd_takeB : (syn.P.map Prod.fst ++ (fields_b.take ev.nf).map Prod.fst).Nodup := by
    rw [← hnfB, List.take_length]; exact hopenB.2.2.2.2.1
  have hidxB_avPriv : (idx_b[i.val]'hi_ltB).AvoidsPriv bev.priv := by
    have havPrivB := syn_ctor_avoidsPriv P b syn bev hlay j c_aux
    have hretAv := havPrivB.2.2.1
    have hsp_eq := openTerm_spine_apps_cv (syn.ret j c_aux)
    rw [hretSpB] at hsp_eq
    rw [← hsp_eq, avoidsPriv_apps_iff_cv] at hretAv
    exact hretAv.2 _ (List.mem_append_right _ (List.getElem_mem hi_ltB))
  have hcolB := reads_collapse_ord hlay bev j c_aux ev.nf le_rfl
    (k := 0) (Δ := Tele.nil) (extraIds := []) .nil rfl (by simpa using hnd_takeB)
    hidxB_cl hidxB_avPriv hidxB_clean.1
    (fun x hx => by
      have hrecEq : recIdsBeforeT fields_b (syn.exits j c_aux) ev.nf =
          recIdsBeforeT fields_b (syn.exits j c_aux) fields_b.length := by rw [hnfB]
      rw [hrecEq] at hx; exact hidxB_clean.2 x hx)
    hr_isB' (by rw [show teleTake (bev.ctor j c_aux).Φ ev.nf le_rfl = ev.Φ from teleTake_full ev.Φ]; exact hty_expB)
  have hcut_eq : ordCut bev a c nOrd le_rfl = ev.nf := by
    unfold ordCut; dsimp only [nOrd]; rw [dite_eq_right (Nat.lt_irrefl _)]
  let e_col_nf := collapseExpr P ev ev.nf le_rfl (ev.is ⟨i.val, hi_ev⟩)
  let htr_cut : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ ≤ ev.nf) (h2 : m₂ ≤ ev.nf)
      (e₀ : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length))
      (T₀ : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₁).length)),
      Reads P.E .all P.ρ syn.universes bev.universes_nodup
        (.ofCtx (ordCtx P ev m₁ h1))
        (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux m₁) (bev.fe.np + (ev.ordBefore m₁).length))
        (OpenTerm.close bev.priv (idx_b[i.val]'hi_ltB)) e₀ →
      (P.E[ordCtx P ev m₁ h1] ⊢ e₀ : T₀) →
      let e₀' : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₂).length) :=
        e₀.rename (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm))
      let T₀' : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore m₂).length) :=
        T₀.rename (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hm))
      Reads P.E .all P.ρ syn.universes bev.universes_nodup
        (.ofCtx (ordCtx P ev m₂ h2))
        (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux m₂) (bev.fe.np + (ev.ordBefore m₂).length))
        (OpenTerm.close bev.priv (idx_b[i.val]'hi_ltB)) e₀' ∧
      (P.E[ordCtx P ev m₂ h2] ⊢ e₀' : T₀') := by
    intro m₁ m₂ hm h1 h2 e₀ T₀ hr ht; subst hm
    have hid : (Fin.cast (rfl : bev.fe.np + (ev.ordBefore m₁).length = bev.fe.np + (ev.ordBefore m₁).length) :
        Ren _ _) = Ren.id := rfl
    rw [hid, Expr.rename_id, Expr.rename_id]; exact ⟨hr, ht⟩
  obtain ⟨hr_cut, hty_cut⟩ := htr_cut hcut_eq.symm le_rfl (ordCut_le_nf bev a c nOrd le_rfl)
    e_col_nf T_colB (by
      have hlift0 : (collapseSubst P ev ev.nf le_rfl).liftN 0 = collapseSubst P ev ev.nf le_rfl :=
        funext fun _ => rfl
      simpa [e_col_nf, ev, collapseExpr, collapseTele, Ctx.substN, axMapCtx, hlift0] using hcolB) hty_colB
  let e_col_cut : Expr P.ζ syn.universes.length (bev.fe.np + (ev.ordBefore (ordCut bev a c nOrd le_rfl)).length) :=
    e_col_nf.rename (Fin.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hcut_eq.symm))
  let ι_ren := ordToDefAuxRen hlay bev hprov a c nOrd le_rfl
  let ti₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd) := e_col_cut.rename ι_ren
  have hE_def := defAuxEnv_envWF (bev := bev) hlay
  have hordCtx_wf : P.E[ordCtx P ev (ordCut bev a c nOrd le_rfl) (ordCut_le_nf bev a c nOrd le_rfl)] ⊢ ok :=
    (collapseSubst_wf P ev (ordCut bev a c nOrd le_rfl) (ordCut_le_nf bev a c nOrd le_rfl)).1
  have hι_wf := ordCtx_ren_wf hlay bev hprov a c nOrd le_rfl
  have hr_defB1 : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup
      (.ofCtx ((ordCtx P ev (ordCut bev a c nOrd le_rfl) (ordCut_le_nf bev a c nOrd le_rfl)).map (baseToDefAux P b syn bev).sigs))
      (localMapT (syn.P.map Prod.fst ++ ordIdsBefore bev j c_aux (ordCut bev a c nOrd le_rfl))
        (bev.fe.np + (ev.ordBefore (ordCut bev a c nOrd le_rfl)).length))
      (OpenTerm.close bev.priv (idx_b[i.val]'hi_ltB)) (e_col_cut.map (baseToDefAux P b syn bev).sigs) := by
    rw [← localTeleMap_ofCtx_cv]
    exact Reads.map (baseToDefAux_extends P b syn bev) hr_cut
  have hty_defB1 := hty_cut.map (baseToDefAux P b syn bev)
  have hclCloseB : (OpenTerm.close bev.priv (idx_b[i.val]'hi_ltB)).toOpen.ClosedAt 0 :=
    term_toOpen_closedAt (openTerm_close_closedAt bev.priv hidxB_cl)
  have hr_defB := reads_rename_ofCtx hE_def ι_ren hclCloseB (hordCtx_wf.map (baseToDefAux P b syn bev))
    hι_wf (ordToDefAuxRen_localMapT hlay bev hprov a c nOrd le_rfl) hr_defB1 hty_defB1
  rw [← Expr.map_rename] at hr_defB
  have hty_defB : ∃ T', (defAuxEnv P b syn bev)[Γ_def] ⊢ ti₀.map (baseToDefAux P b syn bev).sigs : T' := by
    have hsub := hty_defB1.substitution hι_wf
    have hsr : (e_col_cut.map (baseToDefAux P b syn bev).sigs).subst (fun w => .var (ι_ren w)) =
        (e_col_cut.map (baseToDefAux P b syn bev).sigs).rename ι_ren := by
      have h1 := Expr.rename_subst (Subst.id (ζ := defAuxSigs P b syn) (ℓ := syn.universes.length) (n := bev.fe.np + nOrd))
        ι_ren (e_col_cut.map (baseToDefAux P b syn bev).sigs)
      rw [Expr.subst_id] at h1; exact h1.symm
    rw [hsr, ← Expr.map_rename] at hsub
    exact ⟨_, hsub⟩
  -- 5. Meet `hSpecRd` and `hr_defB` via `reads_lvlMapEq_defeq`, then transport to `DefeqNoRec`!
  have hΓ_def_wf : (defAuxEnv P b syn bev)[Γ_def] ⊢ ok := defAuxOrdCtx_wf a c nOrd le_rfl
  have htiK_def_ty : ∃ T_d, (defAuxEnv P b syn bev)[Γ_def] ⊢
      (((((P.E.get e.η).block.ctors e.sort c).targetIndices i).map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}.subst (Subst.liftN e.d nOrd)).map
        (pubToDefAux P b syn bev).sigs : T_d := by
    let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
      b.types.length (Nat.le_refl _)
    have hprePubSigs : prePubEnv.sigs = famAxPrefix P.ζ syn.universes.length b.types.length :=
      axEnvPrefix_sigs P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)
    have hB := P.wf.inductiveWF e.η
    have hty0 := (hB.targetIndices e.sort c) i
    have hty_pub : bev.fe.pubEnv[(((P.E.get e.η).block.params.map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}) ++
        (((((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux nOrd le_rfl).map
          (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us})] ⊢
        ((((P.E.get e.η).block.ctors e.sort c).targetIndices i).map
          (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us} :
        (((P.E.get e.η).block.indexType Level.param e.sort (fun p => .var ⟨p.val, by omega⟩)
          ((P.E.get e.η).block.ctors e.sort c).targetIndices i).map
          (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us} := by
      have h1 := (Defeq.map prePubEnv hty0).instLevel e.us
      rw [hprePubSigs] at h1
      simpa [Ctx.map_append] using h1
    have hblkPub : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
        (P.E.get e.η).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
      have h := Env.get_map prePubEnv e.η
      rw [hprePubSigs] at h; rw [h]; cases P.E.get e.η; rfl
    have hdwf : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ e.d ⊣
        (((P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}) := by
      have h := entryEv_d_substWF P b syn bev a
      dsimp only at h; rwa [hblkPub] at h
    have hΔ_pub : TeleWF bev.fe.pubEnv (fun _ => True)
        (((P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us})
        (((((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux nOrd le_rfl).map
          (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}) := by
      have h1 := (hΔK_wf.map prePubEnv).instLevel (Q := fun _ => True) e.us fun _ => trivial
      rwa [hprePubSigs] at h1
    have hsub_pub := hty_pub.substitution (SubstWF.liftN hΔ_pub hdwf)
    have hsub_def := Defeq.map (pubToDefAux P b syn bev) hsub_pub
    exact ⟨_, hsub_def⟩
  have hSpecRd' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup (.ofCtx Γ_def)
      (localMapT ordIds (bev.fe.np + nOrd))
      (OpenTerm.close bev.priv (specOpen inst.syn.universes us θ fl (retIdx_K[i.val]'hi_ltK)))
      ((((((P.E.get e.η).block.ctors e.sort c).targetIndices i).map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}.subst (Subst.liftN e.d nOrd)).map
        (pubToDefAux P b syn bev).sigs) := by
    have hcast_inst : ∀ {ℓ₁ ℓ₂ : Nat} (hℓ : ℓ₁ = ℓ₂) (us₀ : Fin ℓ₂ → Level syn.universes.length)
        (e₀ : Expr P.ζ ℓ₂ (e.J.nparams + nOrd)),
        ((hℓ ▸ e₀).map (famAxPrefix P.ζ syn.universes.length b.types.length)){hℓ ▸ us₀} =
        (e₀.map (famAxPrefix P.ζ syn.universes.length b.types.length)){us₀} := by
      intro ℓ₁ ℓ₂ hℓ us₀ e₀; subst hℓ; rfl
    have h := hSpecRd
    dsimp only at h
    rw [localTeleMap_ofCtx_cv, hcast_inst hkl e.us] at h
    exact h
  obtain ⟨T_d1, hty_d1⟩ := htiK_def_ty
  obtain ⟨T_d2, hty_d2⟩ := hty_defB
  have hconv_def : (defAuxEnv P b syn bev)[Γ_def] ⊢
      (((((P.E.get e.η).block.ctors e.sort c).targetIndices i).map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}.subst (Subst.liftN e.d nOrd)).map
        (pubToDefAux P b syn bev).sigs ≡
      ti₀.map (baseToDefAux P b syn bev).sigs : T_d1 := by
    have hconv := reads_lvlMapEq_defeq hE_def bev.universes_nodup
      (by rw [localTele_ofCtx_toCtx]; exact hΓ_def_wf) hlvl_i hSpecRd' hr_defB
      (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_d1)
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id, Expr.subst_id] at hconv
    exact hconv
  have hnr := primMap_defeq P b syn bev (unfoldDefAux_defeq hlay hconv_def)
  rw [defAuxOrdCtx_to_ctorOrdCtx, primMap_unfoldDefAux_substParams_cv, primMap_unfoldDefAux_base_cv] at hnr
  exact ⟨ti₀, _, hnr⟩

/-! ### 5. Target state matching (`aux_recTarget_matches`, `ctor-valid.md` §3.2 step 3) -/

/-- Generalized `noPriv_of_reads_P_cv` for any environment `E` and roles `ρ` whose `coord` is `none`
on every `priv a`. -/
private theorem noPriv_of_reads_gen_cv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} (hnone : ∀ a, ρ.coord (priv a) = none)
    {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : OpenTerm} {e : Expr ζ ps.length n}
    (hr : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv t) e) :
    OpenTerm.NoPriv t := by
  induction t generalizing n m Ξ φ e with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => trivial
  | const hd ls =>
    cases hd with
    | name _ => trivial
    | priv a =>
      cases hr with
      | const _ hhd =>
        simp [SessionHead.close, Roles.head, hnone a] at hhd
  | app f a ihf iha =>
    cases hr with
    | app hrf hra => exact ⟨ihf hrf, iha hra⟩
  | lam t b iht ihb =>
    cases hr with
    | lam hrt hrb => exact ⟨iht hrt, ihb hrb⟩
  | pi t b iht ihb =>
    cases hr with
    | pi hrt hrb => exact ⟨iht hrt, ihb hrb⟩
  | letE t v b iht ihv ihb =>
    cases hr with
    | letE hrt hrv hrb => exact ⟨iht hrt, ihv hrv, ihb hrb⟩
  | proj hd idx s ihs =>
    cases hd with
    | name _ =>
      cases hr
      next _ _ _ _ _ _ _ _ hrs => exact ihs hrs
    | priv a =>
      cases hr with
      | proj hcoord _ _ _ _ _ _ _ _ =>
        simp only [SessionHead.close] at hcoord
        rw [hnone a] at hcoord; cases hcoord

/-- Transporting `auxRecTargetKeyMatch` to `NestedRecTargetMatches` (`StateEqNoRec`). -/
theorem aux_recTarget_matches {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields)
    (inst : Installed P (bev.entry a).η) (k' : Fin syn.registry.length)
    (hkm : auxRecTargetKeyMatch P b syn bev a c r_f inst (syn.registry[k']).key) :
    NestedRecTargetMatches (nestedStates P b syn bev) (nestedStates P b syn bev a) c r_f k' := by
  let e := bev.entry a
  let e' := bev.entry k'
  let I := blockOf P b syn bev
  let key := (syn.registry[a]).key
  let key' := (syn.registry[k']).key
  unfold NestedRecTargetMatches
  cases htgt : ((e.J.ctors e.sort c).recursiveTarget r_f) with
  | inl s' =>
    dsimp only [auxRecTargetKeyMatch] at hkm
    rw [htgt] at hkm
    obtain ⟨hocc, _, hlvEq, hpsEq⟩ := hkm
    have hco_s' : P.ρ.coord (inst.b.types[s'.cast (congrArg IndSig.nsorts inst.sig_eq.symm)]).sig.name =
        some (.ind e.η s') := by
      rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
      have hgo_co : ∀ {ιK : IndSig} (hJ : blockSig P₀ bK synK bevK = ιK)
          (ηK : Head P.ζ (.inductive ιK)) (hη : hJ ▸ (Head.here.map extK.sigs) = ηK)
          (s₀ : Fin ιK.nsorts),
          P.ρ.coord (bK.types[s₀.cast (congrArg IndSig.nsorts hJ.symm)]).sig.name = some (.ind ηK s₀) := by
        intro ιK hJ ηK hη s₀
        subst hJ; subst hη
        have hbf : (blockRoles P₀ bK synK bevK).coord (bK.types[s₀]).sig.name = some (.ind .here s₀) := by
          have hlk : blockBind P₀ bK synK bevK (bK.types[s₀]).sig.name = some (.ind .here s₀) := by
            dsimp only [blockBind, blockCoords]
            rw [List.append_assoc, List.append_assoc]
            let formers : List (Name × RoleCoord (ζ := P₀.ζ.snoc (.inductive (blockSig P₀ bK synK bevK)))) :=
              List.ofFn fun j : Fin bK.types.length => ((bK.types[j]).sig.name, RoleCoord.ind .here j)
            have hgoL : ∀ (xs ys : List (Name × RoleCoord (ζ := P₀.ζ.snoc (.inductive (blockSig P₀ bK synK bevK)))))
                (k : Name) (v : RoleCoord), xs.lookup k = some v → (xs ++ ys).lookup k = some v := by
              intro xs ys k v h
              induction xs with
              | nil => cases h
              | cons p rest ih =>
                simp only [List.cons_append, List.lookup] at h ⊢
                split at h
                · exact h
                · exact ih h
            apply hgoL formers
            have hmap : formers.map Prod.fst = bK.types.map (·.sig.name) := by
              apply List.ext_getElem (by simp [formers]) (fun _ _ _ => by simp [formers])
            have hnd : (formers.map Prod.fst).Nodup := hmap ▸ bevK.primNames_nodup
            have hgetLk : ∀ (xs : List (Name × RoleCoord (ζ := P₀.ζ.snoc (.inductive (blockSig P₀ bK synK bevK)))))
                (hnd : (xs.map Prod.fst).Nodup) (k : Fin xs.length),
                xs.lookup (xs[k]).1 = some (xs[k]).2 := by
              intro xs; induction xs with
              | nil => intro _ k; exact Fin.elim0 k
              | cons p rest ih =>
                intro hnd k
                simp only [List.map_cons, List.nodup_cons] at hnd
                cases k using Fin.cases with
                | zero => simp [List.lookup]
                | succ k' =>
                  have hne : (rest[k']).1 ≠ p.1 := fun heq =>
                    hnd.1 (heq ▸ List.mem_map.mpr ⟨rest[k'], List.getElem_mem k'.isLt, rfl⟩)
                  have hbeq : ((rest[k']).1 == p.1) = false := beq_false_of_ne hne
                  have hstep : (p :: rest)[k'.succ] = rest[k'] := rfl
                  dsimp only [List.lookup]
                  rw [hstep, hbeq]
                  exact ih hnd.2 k'
            simpa [formers] using hgetLk formers hnd ⟨s₀.val, by simp [formers]⟩
          simp only [blockRoles, Roles.snocInd, hlk, Option.orElse]
        have h1 := rolesK.coord_mono (bK.types[s₀]).sig.name (.ind .here s₀) hbf
        simpa [RoleCoord.map] using h1
      exact hgo_co sig_eq e.η head_eqK s'
    have hco_k' := (bev.reads.2.2.2.2.2.1 k').1
    rw [hocc] at hco_k'
    rw [hco_s'] at hco_k'
    have hrc : RoleCoord.ind e.η s' = RoleCoord.ind e'.η e'.sort := Option.some.inj hco_k'
    have hrc_proj : ∀ {J₁ J₂ : IndSig} {η₁ : Head P.ζ (.inductive J₁)} {η₂ : Head P.ζ (.inductive J₂)}
        {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts},
        (RoleCoord.ind η₁ s₁ : RoleCoord) = RoleCoord.ind η₂ s₂ →
        J₂ = J₁ ∧ HEq η₂ η₁ ∧ HEq s₂ s₁ := by
      rintro _ _ _ _ _ _ h; cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩
    obtain ⟨hJe, hηe, hse⟩ := hrc_proj hrc
    -- Eliminate dependent equalities via a general lemma on `EntryEv`
    have hgo_inl : ∀ {J₁ J₂ : IndSig} (hJ : J₁ = J₂)
        (η₁ : Head P.ζ (.inductive J₁)) (η₂ : Head P.ζ (.inductive J₂)) (hη : HEq η₁ η₂)
        (s₁ : Fin J₁.nsorts) (s₂ : Fin J₂.nsorts) (hs : HEq s₁ s₂)
        (us₁ : Fin J₁.nlevels → Level syn.universes.length)
        (us₂ : Fin J₂.nlevels → Level syn.universes.length)
        (d₁ : Fin J₁.nparams → Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np)
        (d₂ : Fin J₂.nparams → Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np)
        (hus₁ : ∃ h : (key'.rawLevels.map ULevel.ofRaw).length = J₁.nlevels,
          ∀ i : Fin J₁.nlevels, ULevel.Denotes syn.universes ((key'.rawLevels.map ULevel.ofRaw)[i.val]'(by omega)) (us₁ i))
        (hus₂ : ∃ h : (key.rawLevels.map ULevel.ofRaw).length = J₂.nlevels,
          ∀ i : Fin J₂.nlevels, ULevel.Denotes syn.universes ((key.rawLevels.map ULevel.ofRaw)[i.val]'(by omega)) (us₂ i))
        (hd₁ : ∃ h : (key'.abstractedParams.map OpenTerm.ofDExpr).length = J₁.nparams,
          ∀ q : Fin J₁.nparams,
            Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
              syn.universes bev.universes_nodup (.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
              (OpenTerm.close bev.priv ((key'.abstractedParams.map OpenTerm.ofDExpr)[q.val]'(by omega))) (d₁ q))
        (hd₂ : ∃ h : (key.abstractedParams.map OpenTerm.ofDExpr).length = J₂.nparams,
          ∀ q : Fin J₂.nparams,
            Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
              syn.universes bev.universes_nodup (.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
              (OpenTerm.close bev.priv ((key.abstractedParams.map OpenTerm.ofDExpr)[q.val]'(by omega))) (d₂ q))
        (hty₁ : ∀ q : Fin J₁.nparams,
          bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ d₁ q :
            (bev.fe.pubEnv.get (η₁.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.paramType us₁ d₁ q)
        (hty₂ : ∀ q : Fin J₂.nparams,
          bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ d₂ q :
            (bev.fe.pubEnv.get (η₂.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.paramType us₂ d₂ q),
        StateEqNoRec P.E I
          ⟨J₁, η₁, s₁, us₁, fun q => primMap P b syn bev (d₁ q)⟩
          ⟨J₂, η₂, s₂, us₂, fun q => primMap P b syn bev (d₂ q)⟩ := by
      intro J₁ J₂ hJ η₁ η₂ hη s₁ s₂ hs us₁ us₂ d₁ d₂ hus₁ hus₂ hd₁ hd₂ hty₁ hty₂
      subst hJ; cases eq_of_heq hη; cases eq_of_heq hs
      have husEq : us₁ = us₂ := by
        funext i
        obtain ⟨hl1, hd1⟩ := hus₁
        obtain ⟨hl2, hd2⟩ := hus₂
        have h1 := hd1 i; have h2 := hd2 i
        have hEqTerm : (key'.rawLevels.map ULevel.ofRaw)[i.val]'(by omega) =
            (key.rawLevels.map ULevel.ofRaw)[i.val]'(by omega) := by
          have h1 : key'.rawLevels = key.rawLevels := hlvEq
          simp [h1]
        rw [hEqTerm] at h1
        exact ULevel.Denotes.det bev.universes_nodup h1 h2
      subst husEq
      refine ⟨fun q => primMap P b syn bev (d₁ q), rfl, fun q => ?_⟩
      dsimp only at q
      have hqLt : q.val < J₁.nparams := q.isLt
      obtain ⟨h1, hr1⟩ := hd₁
      obtain ⟨h2, hr2⟩ := hd₂
      have hterm : (key'.abstractedParams.map OpenTerm.ofDExpr)[q.val]'(by omega) =
          (key.abstractedParams.map OpenTerm.ofDExpr)[q.val]'(by omega) := by
        have hEq : key'.abstractedParams = key.abstractedParams := hpsEq
        simp [hEq]
      have hr1' := hr1 q; rw [hterm] at hr1'
      have hE_pub := bev.fe.pubEnv_envWF P.wf
      have hΓ_pub : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ ok := by
        have h := bev.fe.params_wf.map
          (axEnvPrefix P.E (fun s => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length le_rfl)
        simpa [FormerEv.paramsUp, axEnvPrefix_sigs] using h.appendCtxWF .nil
      have hconv_pub : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ d₁ q ≡ d₂ q :
          (bev.fe.pubEnv.get (η₁.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.paramType us₁ d₂ q := by
        have hconv := (reads_lvlMapEq_defeq hE_pub bev.universes_nodup
          (by rw [localTele_ofCtx_toCtx]; exact hΓ_pub)
          (openTermH_lvlMapEq_refl _) (hr2 q) hr1'
          (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty₂ q)).symm
        simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hconv
      have hnr := primMap_defeq P b syn bev hconv_pub
      have hΓ_eq : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map (.step .refl) := by
        simpa [primMapCtx, FormerEv.paramsUp, I, blockOf] using
          axMapCtx_of_prefix (.step (sig := .inductive (blockSig P b syn bev)) .refl)
            (primTerm P b syn bev) bev.fe.params
      have hblkPub : (bev.fe.pubEnv.get (η₁.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
          (P.E.get η₁).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
        have hget := axEnvAux_get_base P.E
          (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length le_rfl η₁
        exact congrArg Entry.block hget |>.trans (Entry.block_map _ _)
      have hblkSnoc : ((P.E.snoc (.inductive I)).get (.there η₁)).block =
          (P.E.get η₁).block.map (.step .refl) := Entry.block_map (P.E.get η₁) (.step .refl)
      have hty_eq : primMap P b syn bev
          ((bev.fe.pubEnv.get (η₁.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.paramType us₁ d₂ q) =
          ((P.E.snoc (.inductive I)).get (.there η₁)).block.paramType us₁ (fun r => primMap P b syn bev (d₂ r)) q := by
        rw [hblkPub, hblkSnoc]
        unfold Inductive.paramType
        dsimp only [Inductive.map, primMap]
        rw [← Ctx.entry_map, ← Expr.map_instL, ← axMap_subst, axMap_of_prefix, Expr.map_instL, Ctx.entry_map]
      rw [hΓ_eq, hty_eq] at hnr
      exact hnr
    rw [NestedState.fam.eq_def]
    dsimp only [nestedStates, NestedState.ofAux, blockOf]
    rw [htgt]
    exact hgo_inl hJe e'.η e.η hηe e'.sort s' hse e'.us e.us e'.d e.d
      (bev.reads.2.2.2.2.2.1 k').2.1 (bev.reads.2.2.2.2.2.1 a).2.1
      ⟨(bev.reads.2.2.2.2.2.1 k').2.2.1, fun q => ((bev.reads.2.2.2.2.2.1 k').2.2.2 q).1⟩
      ⟨(bev.reads.2.2.2.2.2.1 a).2.2.1, fun q => ((bev.reads.2.2.2.2.2.1 a).2.2.2 q).1⟩
      (fun q => entryEv_d_typed P b syn bev k' q) (fun q => entryEv_d_typed P b syn bev a q)
  | inr a₁ =>
    -- Container auxiliary target `a₁`: unpack `inst` and use `reads_primMap` + `Reads.map inst.roles` + `specOpen_reads`!
    dsimp only [auxRecTargetKeyMatch] at hkm
    rw [htgt] at hkm
    rcases inst with ⟨P₀, bK, synK, rsK, bevK, extK, sig_eq, layoutK, rows_subK, head_eqK, rolesK⟩
    have hgo_inr : ∀ {ιK : IndSig} (hJ : blockSig P₀ bK synK bevK = ιK)
        (ηK : Head P.ζ (.inductive ιK)) (hη : hJ ▸ (Head.here.map extK.sigs) = ηK)
        (us_a : Fin ιK.nlevels → Level syn.universes.length)
        (d_a : Fin ιK.nparams → Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np)
        (hus_a : ∃ h : (key.rawLevels.map ULevel.ofRaw).length = ιK.nlevels,
          ∀ i : Fin ιK.nlevels, ULevel.Denotes syn.universes ((key.rawLevels.map ULevel.ofRaw)[i.val]'(by omega)) (us_a i))
        (hd_a : ∃ h : (key.abstractedParams.map OpenTerm.ofDExpr).length = ιK.nparams,
          ∀ q : Fin ιK.nparams,
            Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
              syn.universes bev.universes_nodup (.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
              (OpenTerm.close bev.priv ((key.abstractedParams.map OpenTerm.ofDExpr)[q.val]'(by omega))) (d_a q))
        (hspec_k0 : ∀ (dq : DExpr SessionHead) (e_K T_K : Expr P.ζ synK.universes.length ιK.nparams)
          (θ : Nat → Option OpenTerm),
          (dexprToOpen dq).ClosedAt ιK.nparams →
          Term.LevelsIn synK.universes (dexprToTerm bev.priv dq) →
          (∀ p : Fin ιK.nparams,
            θ ((synK.P.map Prod.fst)[p.val]'(by
              have h1 := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have h2 := bevK.np_eq
              have h3 := congrArg IndSig.nparams hJ
              dsimp only [blockSig] at h3; simp only [List.length_map]; omega)) =
            some (dexprOpenAt syn.P (key.abstractedParams[p.val]'(by
              have h := hd_a.1; simp only [List.length_map] at h; omega)))) →
          Reads P.E .all P.ρ synK.universes bevK.universes_nodup
            (.ofCtx ((show ιK.nlevels = synK.universes.length from congrArg IndSig.nlevels hJ.symm) ▸ (P.E.get ηK).block.params))
            (localMapT (synK.P.map Prod.fst) ιK.nparams)
            ((openAtDepth 0 (synK.P.map Prod.fst) (dexprToOpen dq)).close bev.priv) e_K →
          (P.E[(show ιK.nlevels = synK.universes.length from congrArg IndSig.nlevels hJ.symm) ▸ (P.E.get ηK).block.params] ⊢ e_K : T_K) →
          Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
            syn.universes bev.universes_nodup
            (.ofCtx ((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs))
            (localMapT (syn.P.map Prod.fst) bev.fe.np)
            ((specOpen synK.universes (key.rawLevels.map ULevel.ofRaw) θ id
              (openAtDepth 0 (synK.P.map Prod.fst) (dexprToOpen dq))).close bev.priv)
            ((((e_K.map (famAxPrefix P.ζ syn.universes.length b.types.length)){(show ιK.nlevels = synK.universes.length from congrArg IndSig.nlevels hJ.symm) ▸ us_a}.subst d_a).map
              (pubToDefAux P b syn bev).sigs)) ∧
          ((defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢
            ((((e_K.map (famAxPrefix P.ζ syn.universes.length b.types.length)){(show ιK.nlevels = synK.universes.length from congrArg IndSig.nlevels hJ.symm) ▸ us_a}.subst d_a).map
              (pubToDefAux P b syn bev).sigs)) :
            ((((T_K.map (famAxPrefix P.ζ syn.universes.length b.types.length)){(show ιK.nlevels = synK.universes.length from congrArg IndSig.nlevels hJ.symm) ▸ us_a}.subst d_a).map
              (pubToDefAux P b syn bev).sigs))))
        (a₁' : Fin ιK.nnested)
        (hkm' : let tk := (synK.registry[a₁'.cast (congrArg IndSig.nnested hJ.symm)]).key
          key'.containerOcc = tk.containerOcc ∧
          key'.containerSort = tk.containerSort ∧
          (∃ ls', tk.rawLevels.mapM
              (fun u => (univCopy synK.universes key.rawLevels u).map (·.1)) = some ls' ∧
            key'.rawLevels = ls') ∧
          (∃ ps', tk.abstractedParams.mapM (fun q =>
              (DExpr.copyLevels synK.universes key.rawLevels q).map
                (DExpr.instTerms key.abstractedParams 0)) = some ps' ∧
            key'.abstractedParams = ps')),
        let aux₁ := (P.E.get ηK).block.auxSorts a₁'
        StateEqNoRec P.E I
          (nestedStates P b syn bev k')
          ⟨aux₁.containerSig, aux₁.head, aux₁.sort, (P.E.get ηK).block.auxLevels a₁' us_a,
            fun q => (((aux₁.params q).instSelf ηK).map (.step .refl)){us_a}.subst (fun r => primMap P b syn bev (d_a r))⟩ := by
      intro ιK hJ ηK hη us_a d_a hus_a hd_a hspec_k0 a₁' hkm'
      subst hJ; subst hη
      dsimp only at hkm'
      obtain ⟨hocc, _, ⟨ls', hls'M, hlvEq⟩, ⟨ps', hps'M, hpsEq⟩⟩ := hkm'
      let tk := (synK.registry[a₁']).key
      let e₁ := bevK.entry a₁'
      have hblk : (P.E.get (Head.here.map extK.sigs)).block =
          ((blockOf P₀ bK synK bevK).map (.step .refl)).map extK.sigs := by
        rw [Env.get_map extK Head.here]; rfl
      -- Head and sort match via `rolesK.coord_mono`
      have hco1_P0 : P₀.ρ.coord tk.containerOcc = some (.ind e₁.η e₁.sort) :=
        (bevK.reads.2.2.2.2.2.1 a₁').1
      have hco1_P : P.ρ.coord tk.containerOcc = some (.ind ((e₁.η.map (.step .refl)).map extK.sigs) e₁.sort) := by
        have h1 := (blockRoles_extends P₀ bK synK bevK).coord_mono tk.containerOcc _ hco1_P0
        exact rolesK.coord_mono tk.containerOcc _ h1
      have hco_k' := (bev.reads.2.2.2.2.2.1 k').1
      rw [hocc] at hco_k'
      change P.ρ.coord tk.containerOcc = some (.ind e'.η e'.sort) at hco_k'
      rw [hco1_P] at hco_k'
      have hrc : RoleCoord.ind ((e₁.η.map (.step .refl)).map extK.sigs) e₁.sort = RoleCoord.ind e'.η e'.sort :=
        Option.some.inj hco_k'
      -- Identify `aux₁`'s fields explicitly from `hblk`
      have haux_sig : ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').containerSig = e₁.J := by
        rw [hblk]; rfl
      have haux_head : HEq ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').head ((e₁.η.map (.step .refl)).map extK.sigs) := by
        rw [hblk]; exact HEq.rfl
      have haux_sort : HEq ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').sort e₁.sort := by
        rw [hblk]; exact HEq.rfl
      have haux_lvls : HEq ((P.E.get (Head.here.map extK.sigs)).block.auxLevels a₁' us_a) (fun i => (e₁.us i){us_a}) := by
        rw [hblk]; exact HEq.rfl
      have haux_params : ∀ q : Fin e₁.J.nparams,
          (((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').params (q.cast (congrArg IndSig.nparams haux_sig.symm))).instSelf (Head.here.map extK.sigs) =
          (auxParams P₀ bK synK bevK a₁' q).map extK.sigs := by
        intro q
        have hgoP : ∀ (B : Metalean.Inductive P.ζ (blockSig P₀ bK synK bevK))
            (hB : B = ((blockOf P₀ bK synK bevK).map (.step .refl)).map extK.sigs),
            ((B.auxSorts a₁').params (q.cast (by rw [hB]; rfl))).instSelf (Head.here.map extK.sigs) =
            (auxParams P₀ bK synK bevK a₁' q).map extK.sigs := by
          intro B hB; subst hB
          simp only [Inductive.map, AuxSort.map, blockOf, Fin.cast_eq_self]
          rw [Expr.mapHead_comp]
          trans Expr.instSelf (Head.here.map extK.sigs)
            (Expr.mapHead (((Sigs.Prefix.step .refl).trans extK.sigs).toHeadRen.liftSelf
              (.inductive (blockSig P₀ bK synK bevK))) (auxParams P₀ bK synK bevK a₁' q))
          · congr 2
            ext sig h
            cases h with
            | here => rfl
            | there h' =>
              change Head.there ((Head.there h').map extK.sigs) =
                Head.there (h'.map ((Sigs.Prefix.step .refl).trans extK.sigs))
              exact congrArg Head.there
                (ConcreteCategory.congr_hom ((Head.functor sig).map_comp (Sigs.Prefix.step .refl) extK.sigs) h').symm
          · exact Expr.instSelf_prefix_liftSelf extK.sigs (auxParams P₀ bK synK bevK a₁' q)
        exact hgoP _ hblk
      -- Now eliminate dependent equalities across `e'.J = aux₁.containerSig`
      have hrc_proj : ∀ {J₁ J₂ : IndSig} {η₁ : Head P.ζ (.inductive J₁)} {η₂ : Head P.ζ (.inductive J₂)}
          {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts},
          (RoleCoord.ind η₁ s₁ : RoleCoord) = RoleCoord.ind η₂ s₂ →
          J₂ = J₁ ∧ HEq η₂ η₁ ∧ HEq s₂ s₁ := by
        rintro _ _ _ _ _ _ h; cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩
      obtain ⟨hJe1, hηe1, hse1⟩ := hrc_proj hrc
      have hJe : e'.J = ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').containerSig :=
        hJe1.trans haux_sig.symm
      have hηe : HEq e'.η ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').head :=
        hηe1.trans haux_head.symm
      have hse : HEq e'.sort ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').sort :=
        hse1.trans haux_sort.symm
      -- Build the levels equality on `Fin e₁.J.nlevels` via `univCopy_denotes`
      have hlvls_e1 : ∀ (i : Fin e₁.J.nlevels) (hi' : i.val < e'.J.nlevels),
          e'.us ⟨i.val, hi'⟩ = (e₁.us i){us_a} := by
        intro i hi'
        obtain ⟨hl_k', hd_k'⟩ := (bev.reads.2.2.2.2.2.1 k').2.1
        obtain ⟨hl_1, hd_1⟩ := (bevK.reads.2.2.2.2.2.1 a₁').2.1
        obtain ⟨hl_a, hd_a⟩ := hus_a
        have hlen_key_raw : key.rawLevels.length = synK.universes.length := by
          simp only [List.length_map] at hl_a; exact hl_a
        have hlen_tk_raw : tk.rawLevels.length = e₁.J.nlevels := by
          simp only [List.length_map] at hl_1; exact hl_1
        have hgetM : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
            xs.mapM f = some ys → ∀ (n : Nat) (hn : n < xs.length),
              ∃ hny : n < ys.length, f (xs[n]'hn) = some (ys[n]'hny) := by
          intro α β f xs; induction xs with
          | nil => intro _ _ n hn; simp at hn
          | cons x rest ih =>
            intro ys hm n hn
            simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hm
            obtain ⟨y, hy, ys', hys', rfl⟩ := hm
            cases n with
            | zero => exact ⟨by simp, hy⟩
            | succ n' =>
              obtain ⟨hny, hf⟩ := ih hys' n' (by simp at hn; omega)
              exact ⟨by simp; omega, hf⟩
        have hls'M' : tk.rawLevels.mapM
            (fun u => (univCopy synK.universes key.rawLevels u).map (·.1)) = some ls' := hls'M
        obtain ⟨hls'_lt, hcopy_i⟩ := hgetM hls'M' i.val (by omega)
        simp only [Option.map_eq_some_iff] at hcopy_i
        obtain ⟨⟨u', r_b⟩, huc, hu'eq⟩ := hcopy_i
        have hd1_i : ULevel.Denotes synK.universes (ULevel.ofRaw (tk.rawLevels[i.val]'(by omega))) (e₁.us i) := by
          simpa [tk, List.getElem_map] using hd_1 i
        have hd_copy : ULevel.Denotes syn.universes (ULevel.ofRaw u') ((e₁.us i){us_a}) :=
          univCopy_denotes bevK.universes_nodup bev.universes_nodup hlen_key_raw
            (fun j => by simpa [List.getElem_map] using hd_a j) hd1_i huc
        have hd_k'_i : ULevel.Denotes syn.universes (ULevel.ofRaw u') (e'.us ⟨i.val, hi'⟩) := by
          have h := hd_k' ⟨i.val, hi'⟩
          have hlen_k'_raw : key'.rawLevels.length = e'.J.nlevels := by
            simp only [List.length_map] at hl_k'; exact hl_k'
          have hEq : (key'.rawLevels.map ULevel.ofRaw)[i.val]'(by simp [hlen_k'_raw]; exact hi') = ULevel.ofRaw u' := by
            simp [List.getElem_map, hlvEq, ← hu'eq]
          rwa [hEq] at h
        exact ULevel.Denotes.det bev.universes_nodup hd_k'_i hd_copy
      -- Build the parameter `DefeqNoRec` equality on `Fin e₁.J.nparams` via `specOpen_reads`!
      have hparams_e1 : ∀ (q : Fin e₁.J.nparams) (hq' : q.val < e'.J.nparams),
          let p_target := (((((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').params
            (q.cast (congrArg IndSig.nparams haux_sig.symm))).instSelf (Head.here.map extK.sigs)).map (.step .refl)){us_a}.subst
            (fun r => primMap P b syn bev (d_a r))
          DefeqNoRec P.E I (I.params.map (.step .refl))
            (auxParams P b syn bev k' ⟨q.val, hq'⟩) p_target
            (((P.E.snoc (.inductive I)).get (.there ((e₁.η.map (.step .refl)).map extK.sigs))).block.paramType
              (fun i => (e₁.us i){us_a})
              (fun q' => (((((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').params
                (q'.cast (congrArg IndSig.nparams haux_sig.symm))).instSelf (Head.here.map extK.sigs)).map (.step .refl)){us_a}.subst
                (fun r => primMap P b syn bev (d_a r)))
              q) := by
        intro q hq'
        -- 1. `Reads P.E` for `((aux₁.params q).instSelf ηK) = (auxParams P₀ ... a₁' q).map extK.sigs`
        obtain ⟨hargsLen1, hargsRd1⟩ := (bevK.reads.2.2.2.2.2.1 a₁').2.2
        have hq_tk : q.val < tk.abstractedParams.length := by
          change (tk.abstractedParams.map OpenTerm.ofDExpr).length = e₁.J.nparams at hargsLen1
          simp only [List.length_map] at hargsLen1; omega
        let dq := tk.abstractedParams[q.val]'hq_tk
        have hr_pubK := (hargsRd1 q).1
        have hr_I1 := reads_primMap P₀ bK synK bevK layoutK hr_pubK
        have htele_I1 : localTeleAxMap (.step .refl) (primTerm P₀ bK synK bevK)
            (.ofCtx (bevK.fe.paramsUp bK.types.length)) =
            .ofCtx ((blockOf P₀ bK synK bevK).params.map (.step .refl)) := by
          rw [localTeleAxMap_ofCtx]
          congr 1
          simpa [FormerEv.paramsUp, blockOf] using
            axMapCtx_of_prefix (.step (sig := .inductive (blockSig P₀ bK synK bevK)) .refl)
              (primTerm P₀ bK synK bevK) bevK.fe.params
        rw [htele_I1] at hr_I1
        have hr_PE := Reads.map rolesK hr_I1
        rw [localTeleMap_ofCtx_cv] at hr_PE
        have hctx_PE : ((blockOf P₀ bK synK bevK).params.map (.step .refl)).map extK.sigs =
            (P.E.get (Head.here.map extK.sigs)).block.params := by
          rw [hblk]; rfl
        rw [hctx_PE] at hr_PE
        have hdq_cl : (dexprToOpen dq).ClosedAt synK.P.length := by
          have hcl_t := reads_closedAt hr_pubK
          have hcl_o := openTerm_closedAt_of_close_cv bevK.priv (by
            simpa [dq, tk, List.getElem_map] using hcl_t)
          have hnpK : bevK.fe.np = synK.P.length := by
            have h1 := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have h2 := bevK.np_eq; omega
          rwa [← hnpK]
        have hdq_noP : OpenTerm.NoPriv (OpenTerm.ofDExpr dq) := by
          have hnonePubK : ∀ a', (pubAxRoles P₀ bevK.fe bevK.primNames_nodup bevK.names_fresh).coord (bevK.priv a') = none := by
            intro a'
            have h0 : P₀.ρ.coord (bevK.priv a') = none := coord_none_of_not_mem_rows P₀ (bevK.priv_fresh a').1
            have hnotFam : ∀ s : Fin bK.types.length, primNamesFn bK s ≠ bevK.priv a' := by
              intro s heq
              exact (bevK.priv_fresh a').2 (heq ▸ primNamesFn_mem_blockRowNames bK synK s)
            exact axRoles_coord_none P₀.ρ _ _ _ _ _ _ (bevK.priv a') h0 (fun s _ => hnotFam s)
          exact noPriv_of_reads_gen_cv hnonePubK (by
            simpa [dq, tk, e₁, List.getElem_map] using hr_pubK)
        have hr_PE_priv : Reads P.E .all P.ρ synK.universes bevK.universes_nodup
            (.ofCtx ((P.E.get (Head.here.map extK.sigs)).block.params)) (fun _ => none)
            (dexprToTerm bev.priv dq) ((auxParams P₀ bK synK bevK a₁' q).map extK.sigs) := by
          have hclEq : OpenTerm.close bevK.priv (OpenTerm.ofDExpr dq) = dexprToTerm bev.priv dq :=
            openTerm_close_eq_of_noPriv (priv₁ := bevK.priv) (priv₂ := bev.priv) hdq_noP
          have hr_PE' : Reads P.E .all P.ρ synK.universes bevK.universes_nodup
              (.ofCtx ((P.E.get (Head.here.map extK.sigs)).block.params)) (fun _ => none)
              (OpenTerm.close bevK.priv (OpenTerm.ofDExpr dq)) ((auxParams P₀ bK synK bevK a₁' q).map extK.sigs) := by
            simpa [dq, tk, auxParams, List.getElem_map] using hr_PE
          rwa [hclEq] at hr_PE'
        have hnpK : synK.P.length = (blockSig P₀ bK synK bevK).nparams := by
          have h1 := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h2 := bevK.np_eq; change synK.P.length = bevK.fe.np; omega
        have hndPK : (synK.P.map Prod.fst).Nodup :=
          layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hndPB : (syn.P.map Prod.fst).Nodup :=
          hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hr_PE_open := (reads_openAtDepth_iff bevK.universes_nodup bev.priv
          (xs := synK.P.map Prod.fst) (by simp [hnpK]) hndPK (by simpa [hnpK] using hdq_cl)).mp hr_PE_priv
        -- Typing of `(auxParams P₀ ... a₁' q).map extK.sigs` in `P.E[(P.E.get ηK).block.params]`
        have hty_auxq : P.E[(P.E.get (Head.here.map extK.sigs)).block.params] ⊢
            (auxParams P₀ bK synK bevK a₁' q).map extK.sigs :
            ((P.E.get ((e₁.η.map (.step .refl)).map extK.sigs)).block.paramType
              (fun i => e₁.us i)
              (fun r => (auxParams P₀ bK synK bevK a₁' r).map extK.sigs) q) := by
          have hty0 := (auxSort_params_typed P₀ bK synK bevK a₁' q).toDefeq
          have hty1 := hty0.map extK
          rw [hctx_PE] at hty1
          have hget1 : ((P₀.E.snoc (.inductive (blockOf P₀ bK synK bevK))).get (.there e₁.η)).block.map extK.sigs =
              (P.E.get ((e₁.η.map (.step .refl)).map extK.sigs)).block := by
            have h1 := Env.get_map extK (.there e₁.η)
            exact (Entry.block_map _ _).symm.trans (congrArg Entry.block h1).symm
          have htyEq : ((((P₀.E.snoc (.inductive (blockOf P₀ bK synK bevK))).get (.there e₁.η)).block.paramType
              e₁.us (auxParams P₀ bK synK bevK a₁') q).map extK.sigs) =
              ((P.E.get ((e₁.η.map (.step .refl)).map extK.sigs)).block.paramType
                (fun i => e₁.us i) (fun r => (auxParams P₀ bK synK bevK a₁' r).map extK.sigs) q) := by
            rw [← hget1]
            unfold Inductive.paramType
            dsimp only [Inductive.map]
            rw [Expr.map_subst, Expr.map_instL, Ctx.entry_map]
            rfl
          change P.E[(P.E.get (Head.here.map extK.sigs)).block.params] ⊢
            (auxParams P₀ bK synK bevK a₁' q).map extK.sigs :
            ((((P₀.E.snoc (.inductive (blockOf P₀ bK synK bevK))).get (.there e₁.η)).block.paramType
              e₁.us (auxParams P₀ bK synK bevK a₁') q).map extK.sigs) at hty1
          rw [htyEq] at hty1
          exact hty1
        -- Specialize `hr_PE_open` via `specOpen_reads` at `k = 0`!
        let P_K := synK.P.map Prod.fst
        let ps := key.abstractedParams.map (dexprOpenAt syn.P)
        have hlenPs : ps.length = (blockSig P₀ bK synK bevK).nparams := by
          have h := hd_a.1; simp only [List.length_map] at h; simpa [ps] using h
        let θ : Nat → Option OpenTerm := fun x => (P_K.idxOf? x).bind (ps[·]?)
        have hθ_P : ∀ p : Fin (blockSig P₀ bK synK bevK).nparams,
            θ (P_K[p.val]'(by simp [P_K, hnpK])) =
              some (dexprOpenAt syn.P (key.abstractedParams[p.val]'(by
                have h := hd_a.1; simp only [List.length_map] at h; exact lt_of_lt_of_eq p.isLt h.symm))) := by
          intro p
          have hp1 : p.val < P_K.length := by simp [P_K, hnpK]
          have hp2 : p.val < ps.length := by rw [hlenPs]; exact p.isLt
          change (P_K.idxOf? (P_K[p.val]'hp1)).bind (ps[·]?) = _
          rw [list_idxOf?_eq_of_nodup_getElem_cv hndPK hp1, Option.bind_some, List.getElem?_eq_getElem hp2]
          simp [ps]
        have hdq_lvl : Term.LevelsIn synK.universes (dexprToTerm bev.priv dq) :=
          reads_levelsIn_cv hr_PE_priv
        -- Specialize `hr_PE_open` via `hspec_k0`!
        obtain ⟨hSpec_q, hty_spec_def⟩ := hspec_k0 dq
          ((auxParams P₀ bK synK bevK a₁' q).map extK.sigs)
          ((P.E.get ((e₁.η.map (.step .refl)).map extK.sigs)).block.paramType
            (fun i => e₁.us i)
            (fun r => (auxParams P₀ bK synK bevK a₁' r).map extK.sigs) q)
          θ (by simpa [hnpK] using hdq_cl) hdq_lvl hθ_P hr_PE_open hty_auxq
        -- Match `specOpen` to `key'.abstractedParams[q]` via `specOpen_lvlMapEq_copyLevels_instTerms`!
        have hgetM : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
            xs.mapM f = some ys → ∀ (n : Nat) (hn : n < xs.length),
              ∃ hny : n < ys.length, f (xs[n]'hn) = some (ys[n]'hny) := by
          intro α β f xs; induction xs with
          | nil => intro _ _ n hn; simp at hn
          | cons x rest ih =>
            intro ys hm n hn
            simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hm
            obtain ⟨y, hy, ys', hys', rfl⟩ := hm
            cases n with
            | zero => exact ⟨by simp, hy⟩
            | succ n' =>
              obtain ⟨hny, hf⟩ := ih hys' n' (by simp at hn; omega)
              exact ⟨by simp; omega, hf⟩
        have hps'M' : tk.abstractedParams.mapM (fun q =>
            (DExpr.copyLevels synK.universes key.rawLevels q).map
              (DExpr.instTerms key.abstractedParams 0)) = some ps' := hps'M
        obtain ⟨hps'_lt, hcopy_q⟩ := hgetM hps'M' q.val hq_tk
        simp only [Option.map_eq_some_iff] at hcopy_q
        obtain ⟨dq_copy, hdq_copy, hdq_inst⟩ := hcopy_q
        have hlen_key_raw : key.rawLevels.length = synK.universes.length := by
          have h := hus_a.1; simp only [List.length_map] at h; exact h
        have hlen_key_abs : key.abstractedParams.length = (blockSig P₀ bK synK bevK).nparams := by
          have h := hd_a.1; simp only [List.length_map] at h; exact h
        have habs_cl : ∀ p ∈ key.abstractedParams, (dexprToOpen p).ClosedAt syn.P.length := by
          intro p hp
          obtain ⟨hargsLenA, hargsRdA⟩ := (bev.reads.2.2.2.2.2.1 a).2.2
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
          have hj' : j < (bev.entry a).J.nparams := by
            change j < (syn.registry[a]).key.abstractedParams.length at hj
            simp only [List.length_map] at hargsLenA; omega
          have hcl_t := reads_closedAt (hargsRdA ⟨j, hj'⟩).1
          have hcl_o := openTerm_closedAt_of_close_cv bev.priv (by simpa [List.getElem_map] using hcl_t)
          have hnpB : bev.fe.np = syn.P.length := by
            have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have h2 := bev.np_eq; omega
          rwa [← hnpB]
        have hlvl_q : OpenTermH.LvlMapEq
            (specOpen synK.universes (key.rawLevels.map ULevel.ofRaw) θ id
              (openAtDepth 0 P_K (dexprToOpen dq)))
            (openAtDepth 0 (syn.P.map Prod.fst) (dexprToOpen (ps'[q.val]'hps'_lt))) := by
          have h := specOpen_lvlMapEq_copyLevels_instTerms bevK.universes_nodup hlen_key_raw
            hlen_key_abs (P := syn.P) (P_K := P_K) (fieldIds_K := []) (fieldIds_b := [])
            (by simp [P_K, hnpK]) rfl rfl (by simpa [P_K] using hndPK)
            habs_cl θ id hθ_P (fun _ h => nomatch h) (fun j => Fin.elim0 j)
            (d := dq) (by simpa [hnpK] using hdq_cl) hdq_copy
          rw [← hdq_inst]
          have hnil : ∀ (t : OpenTerm), openAtDepth 0 ([] : List Nat) t = t := by
            intro t
            have hgo : ∀ (t : OpenTerm) (k : Nat),
                OpenTermH.mapVars (fun d i =>
                  if h : 0 + d ≤ i ∧ i - (0 + d) < ([] : List Nat).length then
                    OpenTermH.free (([] : List Nat)[([] : List Nat).length - 1 - (i - (0 + d))]'(by
                      simp only [List.length_nil] at h; omega))
                  else OpenTermH.bound i) (fun _ x => OpenTermH.free x) k t = t := by
              intro t; induction t with
              | bound i => intro k; simp [OpenTermH.mapVars]
              | free x | sort u | const _ _ | natLit _ | strLit _ => intro _; rfl
              | app f a ihf iha => intro k; simp only [OpenTermH.mapVars]; exact congrArg₂ _ (ihf k) (iha k)
              | lam t b iht ihb | pi t b iht ihb =>
                intro k; simp only [OpenTermH.mapVars]; exact congrArg₂ _ (iht k) (ihb (k + 1))
              | letE t v b iht ihv ihb =>
                intro k; simp only [OpenTermH.mapVars, iht k, ihv k, ihb (k + 1)]
              | proj _ _ s ihs => intro k; simp only [OpenTermH.mapVars, ihs k]
            exact hgo t 0
          simpa only [List.append_nil, List.length_nil, hnil, dexprOpenAt] using h
        -- Read `key'.abstractedParams[q]` in `defAuxEnv` from `bev.reads.2.2.2.2.2.1 k'`!
        obtain ⟨hargsLenK', hargsRdK'⟩ := (bev.reads.2.2.2.2.2.1 k').2.2
        have hq_k' : q.val < key'.abstractedParams.length := by
          change (key'.abstractedParams.map OpenTerm.ofDExpr).length = e'.J.nparams at hargsLenK'
          simp only [List.length_map] at hargsLenK'; omega
        have hdk'_eq : key'.abstractedParams[q.val]'hq_k' = ps'[q.val]'hps'_lt := by
          have h1 : key'.abstractedParams[q.val]? = ps'[q.val]? := by rw [hpsEq]
          rw [List.getElem?_eq_getElem hq_k', List.getElem?_eq_getElem hps'_lt] at h1
          exact Option.some.inj h1
        have hr_k'_pub := (hargsRdK' ⟨q.val, hq'⟩).1
        have hr_k'_pub_ps : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
            syn.universes bev.universes_nodup (.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
            (dexprToTerm bev.priv (ps'[q.val]'hps'_lt)) (e'.d ⟨q.val, hq'⟩) := by
          have h1 : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
              syn.universes bev.universes_nodup (.ofCtx (bev.fe.paramsUp b.types.length)) (fun _ => none)
              (dexprToTerm bev.priv (key'.abstractedParams[q.val]'hq_k')) (e'.d ⟨q.val, hq'⟩) := by
            simpa [key', e', dexprToTerm, OpenTerm.ofDExpr, List.getElem_map] using hr_k'_pub
          rwa [hdk'_eq] at h1
        have hdk'_cl : (dexprToOpen (ps'[q.val]'hps'_lt)).ClosedAt bev.fe.np := by
          have hcl_t := reads_closedAt hr_k'_pub_ps
          exact openTerm_closedAt_of_close_cv bev.priv hcl_t
        have hnpB : syn.P.length = bev.fe.np := by
          have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h2 := bev.np_eq; omega
        have hr_k'_open := (reads_openAtDepth_iff bev.universes_nodup bev.priv
          (xs := syn.P.map Prod.fst) (by simp [hnpB]) hndPB hdk'_cl).mp hr_k'_pub_ps
        have hr_k'_def : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
            syn.universes bev.universes_nodup
            (.ofCtx ((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs))
            (localMapT (syn.P.map Prod.fst) bev.fe.np)
            ((openAtDepth 0 (syn.P.map Prod.fst) (dexprToOpen (ps'[q.val]'hps'_lt))).close bev.priv)
            ((e'.d ⟨q.val, hq'⟩).map (pubToDefAux P b syn bev).sigs) := by
          rw [← localTeleMap_ofCtx_cv]
          exact Reads.map (pubToDefAux_extends P b syn bev) hr_k'_open
        -- Typing of both sides in `defAuxEnv`
        have hE_def := defAuxEnv_envWF (bev := bev) hlay
        have hΓ_pub : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ ok := by
          have h := bev.fe.params_wf.map
            (axEnvPrefix P.E (fun s => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length le_rfl)
          simpa [FormerEv.paramsUp, axEnvPrefix_sigs] using h.appendCtxWF .nil
        have hΓ_def : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢ ok :=
          hΓ_pub.map (pubToDefAux P b syn bev)
        -- Meet via `reads_lvlMapEq_defeq`, unfold `defAux`, and apply `primMap_defeq`!
        have hconv_def : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢
            ((e'.d ⟨q.val, hq'⟩).map (pubToDefAux P b syn bev).sigs) ≡
            (((((auxParams P₀ bK synK bevK a₁' q).map extK.sigs).map
              (famAxPrefix P.ζ syn.universes.length b.types.length)){us_a}.subst d_a).map
              (pubToDefAux P b syn bev).sigs) :
            (((((P.E.get ((e₁.η.map (.step .refl)).map extK.sigs)).block.paramType
              (fun i => e₁.us i)
              (fun r => (auxParams P₀ bK synK bevK a₁' r).map extK.sigs) q).map
              (famAxPrefix P.ζ syn.universes.length b.types.length)){us_a}.subst d_a).map
              (pubToDefAux P b syn bev).sigs) := by
          have hconv := (reads_lvlMapEq_defeq hE_def bev.universes_nodup
            (by rw [localTele_ofCtx_toCtx]; exact hΓ_def) hlvl_q
            hSpec_q hr_k'_def
            (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty_spec_def)).symm
          simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hconv
        have hnr := primMap_defeq P b syn bev (unfoldDefAux_defeq hlay hconv_def)
        -- Simplify LHS, RHS, context, and type!
        have hΓ_nr : primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev
            ((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs)) =
            I.params.map (.step .refl) := by
          have h1 := defAuxOrdCtx_to_ctorOrdCtx P b syn bev a c 0 (Nat.zero_le _)
          simpa [defAuxOrdCtx, NestedState.ctorOrdCtx, Ctx.substN, I, blockOf] using h1
        have hlhs_nr : primMap P b syn bev (unfoldDefAux P b syn bev
            ((e'.d ⟨q.val, hq'⟩).map (pubToDefAux P b syn bev).sigs)) =
            auxParams P b syn bev k' ⟨q.val, hq'⟩ := by
          rw [unfoldDefAux_pub]; rfl
        have hrhs_nr : primMap P b syn bev (unfoldDefAux P b syn bev
            (((((auxParams P₀ bK synK bevK a₁' q).map extK.sigs).map
              (famAxPrefix P.ζ syn.universes.length b.types.length)){us_a}.subst d_a).map
              (pubToDefAux P b syn bev).sigs)) =
            (((((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').params
              (q.cast (congrArg IndSig.nparams haux_sig.symm))).instSelf (Head.here.map extK.sigs)).map (.step .refl)){us_a}.subst
              (fun r => primMap P b syn bev (d_a r)) := by
          rw [haux_params q, unfoldDefAux_pub]
          dsimp only [primMap]
          rw [← Expr.map_instL, ← axMap_subst, axMap_of_prefix, Expr.map_instL]
        have hty_nr : primMap P b syn bev (unfoldDefAux P b syn bev
            (((((P.E.get ((e₁.η.map (.step .refl)).map extK.sigs)).block.paramType
              (fun i => e₁.us i)
              (fun r => (auxParams P₀ bK synK bevK a₁' r).map extK.sigs) q).map
              (famAxPrefix P.ζ syn.universes.length b.types.length)){us_a}.subst d_a).map
              (pubToDefAux P b syn bev).sigs)) =
            ((P.E.snoc (.inductive I)).get (.there ((e₁.η.map (.step .refl)).map extK.sigs))).block.paramType
              (fun i => (e₁.us i){us_a})
              (fun q' => (((((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').params
                (q'.cast (congrArg IndSig.nparams haux_sig.symm))).instSelf (Head.here.map extK.sigs)).map (.step .refl)){us_a}.subst
                (fun r => primMap P b syn bev (d_a r)))
              q := by
          rw [unfoldDefAux_pub]
          have hblkSnoc : ((P.E.snoc (.inductive I)).get (.there ((e₁.η.map (.step .refl)).map extK.sigs))).block =
              (P.E.get ((e₁.η.map (.step .refl)).map extK.sigs)).block.map (.step .refl) :=
            Entry.block_map _ _
          rw [hblkSnoc]
          unfold Inductive.paramType
          dsimp only [Inductive.map, primMap]
          rw [← Expr.map_instL, ← axMap_subst, axMap_of_prefix, Expr.map_instL, Expr.map_subst,
            Expr.map_instL, Expr.instL_subst, Expr.subst_subst, Expr.instL_instL]
          congr 1
          · funext r
            rw [haux_params (Fin.castLE (Nat.le_of_lt q.isLt) r)]
            rfl
          · rw [Ctx.entry_map]; rfl
        rw [hΓ_nr, hlhs_nr, hrhs_nr, hty_nr] at hnr
        exact hnr
      -- Package `hJe`, `hηe`, `hse`, `hlvls_e1`, `hparams_e1` into `StateEqNoRec`!
      have hpack : ∀ {J₁ J₂ : IndSig} (hJ1 : J₁ = e₁.J) (hJ2 : J₂ = e₁.J)
          (η₁ : Head P.ζ (.inductive J₁)) (η₂ : Head P.ζ (.inductive J₂))
          (hη1 : HEq η₁ ((e₁.η.map (.step .refl)).map extK.sigs))
          (hη2 : HEq η₂ ((e₁.η.map (.step .refl)).map extK.sigs))
          (s₁ : Fin J₁.nsorts) (s₂ : Fin J₂.nsorts)
          (hs1 : HEq s₁ e₁.sort) (hs2 : HEq s₂ e₁.sort)
          (ls₁ : Fin J₁.nlevels → Level syn.universes.length)
          (ls₂ : Fin J₂.nlevels → Level syn.universes.length)
          (hls1 : ∀ (i : Fin e₁.J.nlevels) (hi : i.val < J₁.nlevels), ls₁ ⟨i.val, hi⟩ = (e₁.us i){us_a})
          (hls2 : HEq ls₂ (fun i => (e₁.us i){us_a}))
          (ps₁ : Fin J₁.nparams → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np)
          (ps₂ : Fin J₂.nparams → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np)
          (hps : ∀ (q : Fin e₁.J.nparams) (hq1 : q.val < J₁.nparams) (hq2 : q.val < J₂.nparams),
            DefeqNoRec P.E I (I.params.map (.step .refl))
              (ps₁ ⟨q.val, hq1⟩) (ps₂ ⟨q.val, hq2⟩)
              (((P.E.snoc (.inductive I)).get (.there ((e₁.η.map (.step .refl)).map extK.sigs))).block.paramType
                (fun i => (e₁.us i){us_a})
                (fun q' => ps₂ ⟨q'.val, by have := congrArg IndSig.nparams hJ2; omega⟩) q)),
          StateEqNoRec P.E I ⟨J₁, η₁, s₁, ls₁, ps₁⟩ ⟨J₂, η₂, s₂, ls₂, ps₂⟩ := by
        intro J₁ J₂ hJ1 hJ2 η₁ η₂ hη1 hη2 s₁ s₂ hs1 hs2 ls₁ ls₂ hls1 hls2 ps₁ ps₂ hps
        subst hJ1; subst hJ2
        cases eq_of_heq hη1; cases eq_of_heq hη2
        cases eq_of_heq hs1; cases eq_of_heq hs2
        cases eq_of_heq hls2
        have hlsEq : ls₁ = fun i => (e₁.us i){us_a} := funext fun i => hls1 i i.isLt
        subst hlsEq
        exact ⟨ps₁, rfl, fun q => hps q q.isLt q.isLt⟩
      exact hpack hJe1 haux_sig
        e'.η ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').head
        hηe1 haux_head
        e'.sort ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').sort
        hse1 haux_sort
        e'.us ((P.E.get (Head.here.map extK.sigs)).block.auxLevels a₁' us_a)
        hlvls_e1 haux_lvls
        (fun q => auxParams P b syn bev k' q)
        (fun q => ((((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').params q).instSelf
          (Head.here.map extK.sigs) |>.map (.step .refl)){us_a}.subst (fun r => primMap P b syn bev (d_a r)))
        (fun q hq1 hq2 => by
          have h := hparams_e1 q hq1
          have hqEq : ∀ (r : Fin e₁.J.nparams) (hr2 : r.val < ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').containerSig.nparams),
              (⟨r.val, hr2⟩ : Fin ((P.E.get (Head.here.map extK.sigs)).block.auxSorts a₁').containerSig.nparams) =
              r.cast (congrArg IndSig.nparams haux_sig.symm) := fun _ _ => Fin.ext rfl
          simpa only [hqEq] using h)
    rw [NestedState.fam.eq_def]
    dsimp only [nestedStates, NestedState.ofAux, blockOf]
    rw [htgt]
    exact hgo_inr sig_eq e.η head_eqK e.us e.d
      (bev.reads.2.2.2.2.2.1 a).2.1
      ⟨(bev.reads.2.2.2.2.2.1 a).2.2.1, fun q => ((bev.reads.2.2.2.2.2.1 a).2.2.2 q).1⟩
      (fun dq e_K T_K θ hd_cl hd_lvl hθ hr_open hty_K => by
        have hkl : synK.universes.length = e.J.nlevels := congrArg IndSig.nlevels sig_eq
        have hPK_len : (synK.P.map Prod.fst).length = e.J.nparams := by
          have h1 : synK.P.length = bK.params := layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h2 : bevK.fe.np = bK.params := bevK.np_eq
          have h3 : bevK.fe.np = e.J.nparams := congrArg IndSig.nparams sig_eq
          simp only [List.length_map]; omega
        have hndPK : (synK.P.map Prod.fst).Nodup :=
          layoutK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hndPB : (syn.P.map Prod.fst).Nodup :=
          hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsr := specOpen_reads (P := P) (b := b) (syn := syn) (bev := bev) hlay a
          bevK.universes_nodup hkl
          (by
            obtain ⟨hl_a, hd_a_l⟩ := (bev.reads.2.2.2.2.2.1 a).2.1
            have hl_a' : (syn.registry[a]).key.rawLevels.length = e.J.nlevels := by
              simpa only [List.length_map] using hl_a
            rw [List.forall₂_iff_get]
            refine ⟨by simp [hkl]; exact hl_a', fun j h1 h2 => ?_⟩
            simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
            have h := hd_a_l (Fin.cast hkl ⟨j, by simp at h2; exact h2⟩)
            simpa only [List.getElem_map, Fin.val_cast] using h)
          (k := 0) (Δ_K := Tele.nil) .nil (d := dq) hd_cl hd_lvl
          (P_K := synK.P.map Prod.fst) (fieldIds_K := []) (fieldIds_b := [])
          hPK_len rfl rfl (by simpa using hndPK) (by simpa using hndPB)
          θ id hθ (fun _ h => nomatch h) (fun j => Fin.elim0 j)
          (by simpa [hkl] using hr_open) (by simpa [hkl] using hty_K)
        have hty_res : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢
            ((((e_K.map (famAxPrefix P.ζ syn.universes.length b.types.length)){hkl.symm ▸ e.us}.subst e.d).map
              (pubToDefAux P b syn bev).sigs)) :
            ((((T_K.map (famAxPrefix P.ζ syn.universes.length b.types.length)){hkl.symm ▸ e.us}.subst e.d).map
              (pubToDefAux P b syn bev).sigs)) := by
          have h1 := (hty_K.map (axEnvPrefix P.E (fun s => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length le_rfl)).instLevel (hkl.symm ▸ e.us)
          have h2 := h1.map (pubToDefAux P b syn bev)
          rw [axEnvPrefix_sigs] at h2
          have hsub_pub := entryEv_d_substWF P b syn bev a
          dsimp only at hsub_pub
          have hblkPubA : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
              (P.E.get e.η).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
            have hget := axEnvAux_get_base P.E
              (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s)) b.types.length le_rfl e.η
            exact congrArg Entry.block hget |>.trans (Entry.block_map _ _)
          rw [hblkPubA] at hsub_pub
          have hsub_wf : (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢
              (fun p => (e.d p).map (pubToDefAux P b syn bev).sigs) ⊣
              ((((P.E.get e.η).block.params.map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).map
                (pubToDefAux P b syn bev).sigs) := by
            intro v
            have hv := Defeq.map (pubToDefAux P b syn bev) (hsub_pub v)
            rw [Expr.map_subst, ← Ctx.get_map] at hv
            exact hv
          have hsub_cast : ∀ {ℓ₁ ℓ₂ : Nat} (hℓ : ℓ₂ = ℓ₁)
              (G : Ctx P.ζ ℓ₂ 0 e.J.nparams)
              (us₀ : Fin ℓ₂ → Level syn.universes.length),
              (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢
                (fun p => (e.d p).map (pubToDefAux P b syn bev).sigs) ⊣
                (((G.map (famAxPrefix P.ζ syn.universes.length b.types.length)){us₀}).map (pubToDefAux P b syn bev).sigs) →
              (defAuxEnv P b syn bev)[(bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs] ⊢
                (fun p => (e.d p).map (pubToDefAux P b syn bev).sigs) ⊣
                ((((hℓ ▸ G).map (famAxPrefix P.ζ syn.universes.length b.types.length)){hℓ ▸ us₀}).map (pubToDefAux P b syn bev).sigs) := by
            intro ℓ₁ ℓ₂ hℓ G us₀ h; subst hℓ; exact h
          have hsub_wf' := hsub_cast hkl.symm (P.E.get e.η).block.params e.us hsub_wf
          have hres := h2.substitution hsub_wf'
          simpa [Expr.map_subst, Expr.map_instL] using hres
        have hsr' : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
            syn.universes bev.universes_nodup
            (.ofCtx ((bev.fe.paramsUp b.types.length).map (pubToDefAux P b syn bev).sigs))
            (localMapT (syn.P.map Prod.fst) bev.fe.np)
            ((specOpen synK.universes (key.rawLevels.map ULevel.ofRaw) θ id
              (openAtDepth 0 (synK.P.map Prod.fst) (dexprToOpen dq))).close bev.priv)
            ((((e_K.map (famAxPrefix P.ζ syn.universes.length b.types.length)){hkl.symm ▸ e.us}.subst e.d).map
              (pubToDefAux P b syn bev).sigs)) := by
          have hsub0 : Subst.liftN e.d 0 = e.d := funext fun _ => rfl
          simpa [localTeleMap_ofCtx_cv, Ctx.substN, key, e, hsub0] using hsr
        exact ⟨hsr', hty_res⟩)
      a₁ hkm

end Model



