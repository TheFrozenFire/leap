import Proof.Nbe.FragmentInfer

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Closure links

A link whose source is a closure links it to a closure of the same fragment λ
whose captures are linked (`ClosLinked`): hereditarily, each capture link
again a link of this kind, and each carrying a property `P` its consumer
proves of links. Every recorded link has this shape:
- a reflexive link of a fragment value: its captures are reflexive
  (`ClosLinked.refl`);
- a tag variant of either endpoint: the captures' links across the variant
  environments (`ClosLinked.variant`, `ClosLinked.variantL`);
- two evaluations of one bound variable, of one λ, or of one application
  (`ClosLinked.sameOcc`). An application's evaluations apply the linked
  function cells to the linked argument cells: a closure function has a
  linked closure of the same λ, and the two β runs evaluate its body, a
  bound variable or a λ, under the captures pushed with the arguments. Their
  results are the argument cells, linked captures, or closures of one inner
  λ over those cells: the β runs unfold into the body's evaluations.
The unfolding reads the links the closure link carries, so it is structural:
no measure beyond the link's own structure is needed. -/

universe v

variable {V : Type v} [SetTheory V]

/-! ## Variants -/

theorem TagRel.varOf_trans {fits : U32 → nbe.Class → Prop} {kind : TagKind} {a b c : kind.Code}
    (h₁ : b = a ∨ TagRel fits kind a b) (h₂ : c = b ∨ TagRel fits kind b c) : c = a ∨ TagRel fits kind a c := by
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  · exact Or.inl rfl
  · exact Or.inr h₂
  · exact Or.inr h₁
  · exact Or.inr (TagRel.trans h₁ h₂)

theorem TagVariant.rigidVar_inv {fits : U32 → nbe.Class → Prop} {k : Nat} {A c : CVal}
    (h : TagVariant fits (.rigidVar k A) c) : c = .rigidVar k A := by
  obtain ⟨h', es', rfl, hh, hs⟩ := TagVariant.neutral_inv h
  rw [hh.rigid_inv, hs.nil_inv]; rfl

theorem varOf_rigidVar {fits : U32 → nbe.Class → Prop} {k : Nat} {A c : CVal}
    (h : c = .rigidVar k A ∨ TagVariant fits (.rigidVar k A) c) : c = .rigidVar k A := by
  rcases h with h | h
  · exact h
  · exact h.rigidVar_inv

theorem varOf_sort {fits : U32 → nbe.Class → Prop} {u : Lvl} {c : CVal}
    (h : c = .sort u ∨ TagVariant fits (.sort u) c) : c = .sort u := by
  rcases h with h | h
  · exact h
  · exact h.sort_inv

theorem varOf_lam {fits : U32 → nbe.Class → Prop} {d b : Std.U32} {σ : CEnv} {c : CVal}
    (h : c = .lam d σ b ∨ TagVariant fits (.lam d σ b) c) :
    ∃ σ', c = .lam d σ' b ∧ (σ' = σ ∨ CEnv.TagVariant fits σ σ') := by
  rcases h with rfl | h
  · exact ⟨σ, rfl, Or.inl rfl⟩
  · cases h with
    | lam hσ => exact ⟨_, rfl, Or.inr hσ⟩

theorem ValComplete.varOf {W : World} {c c' : CVal} (h : ValComplete W c)
    (hv : c' = c ∨ TagVariant W.ClassFits c c') : ValComplete W c' := by
  rcases hv with rfl | hv
  · exact h
  · exact ⟨h.1.tagVariant hv, (TagVariant.isLamType_iff hv).not.mp h.2⟩

theorem ValComplete.of_variant {W : World} {c c' : CVal} (h : ValComplete W c')
    (hv : TagVariant W.ClassFits c c') : ValComplete W c :=
  h.varOf (Or.inr (TagRel.symm hv))

section ClosLink

variable {W : World} {tr : Trace}

theorem DerivesT.apply_not_lam {Δ F A R t} (h : DerivesT W tr Δ (.apply F A R) t) (hF : ¬ IsLam F) :
    ¬ IsLam R := by
  cases h <;> simp_all [IsLam]

theorem TagVariant.not_lam {fits : U32 → nbe.Class → Prop} {c c' : CVal} (h : TagVariant fits c c')
    (hc : ¬ IsLam c) : ¬ IsLam c' := by
  cases h <;> simp_all [IsLam]

/-- A fragment value is in weak-head normal form. -/
theorem Derives.whnf_fragVal {Δ v P} (hv : FragVal W v) (h : Derives W Δ (.whnf v P)) : P = v := by
  generalize hf : Form.whnf v P = f at h
  cases h with
  | whnfRefl => cases hf; rfl
  | whnfStep hs _ =>
    cases hf
    cases hv with
    | sort => cases hs
    | rigid _ => unfold CVal.rigidVar at hs; cases hs
    | lam _ _ _ => cases hs
  | _ => cases hf

/-- A λ type is in weak-head normal form. -/
theorem Derives.whnf_lamType {Δ d σ b P} (h : Derives W Δ (.whnf (.lamType d σ b) P)) : P = .lamType d σ b := by
  generalize hf : Form.whnf (.lamType d σ b) P = f at h
  cases h with
  | whnfRefl => cases hf; rfl
  | whnfStep hs _ => cases hf; cases hs
  | _ => cases hf

theorem FragVal.not_isPi {c : CVal} (h : FragVal W c) : ¬ IsPi c := by
  cases h <;> simp [IsPi, CVal.rigidVar]

theorem FragVal.tagVariant {c : CVal} (h : FragVal W c) : ∀ {c'}, TagVariant W.ClassFits c c' → FragVal W c' := by
  induction h with
  | sort => intro c' hv; rw [hv.sort_inv]; exact .sort
  | rigid hA _ => intro c' hv; rw [hv.rigidVar_inv]; exact .rigid hA
  | lam hd hb _ ih =>
    intro c' hv
    cases hv with
    | lam hσ =>
      exact .lam hd hb fun i c hi h => by
        obtain ⟨c₀, h₀, hv₀⟩ := CEnv.TagVariant.cell_rev hσ h
        exact ih i c₀ hi h₀ hv₀

/-- A rigid variable of a fragment value's type applied to an argument has no
value type: its type is not Π-like. -/
theorem Derives.vtype_rigidApp {Δ g k A₀ c t} (hA : FragVal W A₀) (h : Derives W Δ (.vtype g c t)) :
    (∃ a es, c = .neutral (.rigid k A₀) (.app a :: es)) → False := by
  generalize hf : Form.vtype g c t = f at h
  induction h generalizing c t with
  | vNeutral hh hs =>
    cases hf
    rintro ⟨a, es, heq⟩
    cases heq
    cases hh
    cases hs with
    | spineAppIO hw hpi _ _ => exact hA.not_isPi (hw.whnf_fragVal hA ▸ hpi)
    | spineAppFull hw hpi _ _ _ _ _ _ => exact hA.not_isPi (hw.whnf_fragVal hA ▸ hpi)
  | vtypeVariant hv _ ih =>
    cases hf
    rintro ⟨a, es, rfl⟩
    obtain ⟨h', es', rfl, hh, hs⟩ := TagVariant.neutral_inv hv
    rw [hh.rigid_inv] at ih
    obtain ⟨a', es'', rfl, -, -⟩ := hs.app_inv
    exact ih rfl ⟨_, _, rfl⟩
  | vPiIO hpi _ =>
    cases hf
    rintro ⟨a, es, rfl⟩
    simp [IsPi] at hpi
  | _ => cases hf <;> rintro ⟨_, _, h⟩ <;> cases h

/-- Applying a rigid variable gives the neutral with the argument appended. -/
theorem DerivesT.apply_rigid_inv {Δ k A₀ a c t} (h : DerivesT W tr Δ (.apply (.rigidVar k A₀) a c) t) :
    c = .neutral (.rigid k A₀) [.app a] := by
  unfold CVal.rigidVar at h
  cases h <;> simp_all

/-- Linked environments pushed with linked cells are linked. -/
theorem CellsLinkedT.push {Δ arg M} {m : Nat → Prop} {σ σ' : CEnv} {a a' : CVal} {S : Finset Nat}
    (h : CellsLinkedT W tr Δ arg M (fun i => m (i + 1)) σ σ' S)
    (h₀ : m 0 → ∃ S₀, S₀ ⊆ S ∧ ProvT W tr Δ arg M a a' S₀) :
    CellsLinkedT W tr Δ arg M m (σ.push a) (σ'.push a') S := by
  refine ⟨by simpa using h.1, fun i hi => ?_, fun i c c' hi hc hc' => ?_⟩
  · cases i with
    | zero => simp
    | succ i => simpa using h.2.1 i hi
  · cases i with
    | zero =>
      simp only [CEnv.cell_push_zero, Option.some.injEq] at hc hc'
      subst hc hc'
      exact h₀ hi
    | succ i =>
      simp only [CEnv.cell_push_succ] at hc hc'
      exact h.2.2 i c c' hi hc hc'

/-- **Closure links**: a closure source linked to a closure of the same
fragment λ, its captures linked by recorded links satisfying `P` and again
closure links, their roots within the link's. -/
inductive ClosLinked (W : World) (tr : Trace) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (M : Nat)
    (P : CVal → CVal → Finset Nat → Prop) : CVal → CVal → Finset Nat → Prop
  | other {x y S} : ¬ IsLam x → ClosLinked W tr Δ arg M P x y S
  | lam {d b : Std.U32} {σ σ' : CEnv} {S : Finset Nat} {Sf : Nat → Finset Nat} : FragDom W d → FragUnder W b →
      σ.subst = σ'.subst → (∀ i, ClosureMentions W d b i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) →
      (∀ i, ClosureMentions W d b i → Sf i ⊆ S) →
      (∀ i c c', ClosureMentions W d b i → σ.cell i = some c → σ'.cell i = some c' →
        ProvT W tr Δ arg M c c' (Sf i) ∧ P c c' (Sf i)) →
      (∀ i c c', ClosureMentions W d b i → σ.cell i = some c → σ'.cell i = some c' →
        ClosLinked W tr Δ arg M P c c' (Sf i)) →
      ClosLinked W tr Δ arg M P (.lam d σ b) (.lam d σ' b) S

variable {Δ : Ctx} {arg : Nat → CVal → Option CVal} {M : Nat} {P : CVal → CVal → Finset Nat → Prop}

theorem ClosLinked.mono {x y S S'} (h : ClosLinked W tr Δ arg M P x y S) (hS : S ⊆ S') :
    ClosLinked W tr Δ arg M P x y S' := by
  cases h with
  | other hx => exact .other hx
  | lam hd hb hs hc hSf hl hcl => exact .lam hd hb hs hc (fun i hi => (hSf i hi).trans hS) hl hcl

/-- **A reflexive link of a fragment value is a closure link**, given `P` on
reflexive links. -/
theorem ClosLinked.refl (hP : ∀ c, FragVal W c → c.Below M → DesigFresh arg c → P c c ∅) {c : CVal}
    (hv : FragVal W c) : c.Below M → DesigFresh arg c → ClosLinked W tr Δ arg M P c c ∅ := by
  induction hv with
  | sort => intro _ _; exact .other (by simp [IsLam])
  | rigid _ _ => intro _ _; exact .other (by simp [IsLam, CVal.rigidVar])
  | @lam d σ b hd hb hcells ih =>
    intro hc hf
    have hcb : ∀ i c, σ.cell i = some c → c.Below M := fun i c h => CEnv.Below.cell hc h
    have hcf : ∀ i c, σ.cell i = some c → DesigFresh arg c := fun i c h k D a ha => CEnv.Fresh.cell (hf k D a ha) h
    refine .lam (Sf := fun _ => ∅) hd hb rfl (fun _ _ => Iff.rfl) (fun _ _ => le_rfl) (fun i c c' hi h h' => ?_)
      (fun i c c' hi h h' => ?_)
    · rw [h] at h'; cases h'
      exact ⟨.refl (hcb i c h) (hcf i c h) (hcells i c hi h), hP c (hcells i c hi h) (hcb i c h) (hcf i c h)⟩
    · rw [h] at h'; cases h'
      exact ih i c hi h (hcb i c h) (hcf i c h)

/-- **Closure links extend across a variant of the target**, given `P` does. -/
theorem ClosLinked.variant (hP : ∀ c₀ c c' S, ProvT W tr Δ arg M c₀ c S → P c₀ c S → TagVariant W.ClassFits c c' →
      P c₀ c' S) {c₀ c S} (h : ClosLinked W tr Δ arg M P c₀ c S) :
    ∀ {c'}, TagVariant W.ClassFits c c' → ClosLinked W tr Δ arg M P c₀ c' S := by
  induction h with
  | other hx => intro _ _; exact .other hx
  | @lam d b σ σ' S Sf hd hb hs hc hSf hl _ ih =>
    intro c' hv
    cases hv with
    | @lam _ _ _ σ'' hσ =>
      refine .lam (σ' := σ'') hd hb (hs.trans (CEnv.TagVariant.subst_eq hσ)) (fun i hi => ?_) hSf
        (fun i c₀ c'' hi h₀ h'' => ?_) (fun i c₀ c'' hi h₀ h'' => ?_)
      · rw [hc i hi]
        exact ⟨fun h => CEnv.TagVariant.cell_isSome hσ h, fun h => CEnv.TagVariant.cell_isSome (TagRel.symm hσ) h⟩
      · obtain ⟨c', h', hv'⟩ := CEnv.TagVariant.cell_rev hσ h''
        obtain ⟨hp, hpP⟩ := hl i c₀ c' hi h₀ h'
        exact ⟨.variant hp hv', hP _ _ _ _ hp hpP hv'⟩
      · obtain ⟨c', h', hv'⟩ := CEnv.TagVariant.cell_rev hσ h''
        exact ih i c₀ c' hi h₀ h' hv'

/-- **Closure links extend across a variant of the source**, given `P` does. -/
theorem ClosLinked.variantL (hP : ∀ c₀ c₀' c S, ProvT W tr Δ arg M c₀ c S → P c₀ c S →
      TagVariant W.ClassFits c₀ c₀' → P c₀' c S) {c₀ c S} (h : ClosLinked W tr Δ arg M P c₀ c S) :
    ∀ {c₀'}, TagVariant W.ClassFits c₀ c₀' → ClosLinked W tr Δ arg M P c₀' c S := by
  induction h with
  | other hx => intro _ hv; exact .other (hv.not_lam hx)
  | @lam d b σ σ' S Sf hd hb hs hc hSf hl _ ih =>
    intro c₀' hv
    cases hv with
    | @lam _ _ _ σ₁ hσ =>
      refine .lam (σ := σ₁) hd hb ((CEnv.TagVariant.subst_eq hσ).symm.trans hs) (fun i hi => ?_) hSf
        (fun i c₁ c' hi h₁ h' => ?_) (fun i c₁ c' hi h₁ h' => ?_)
      · rw [← hc i hi]
        exact ⟨fun h => CEnv.TagVariant.cell_isSome (TagRel.symm hσ) h, fun h => CEnv.TagVariant.cell_isSome hσ h⟩
      · obtain ⟨c₀, h₀, hv'⟩ := CEnv.TagVariant.cell_rev hσ h₁
        obtain ⟨hp, hpP⟩ := hl i c₀ c' hi h₀ h'
        exact ⟨.variantL hp hv', hP _ _ _ _ hp hpP hv'⟩
      · obtain ⟨c₀, h₀, hv'⟩ := CEnv.TagVariant.cell_rev hσ h₁
        exact ih i c₀ c' hi h₀ h' hv'

theorem DerivesT.evalSort_inv {Δ σ e j v n} (hn : W.node e = some (.Sort j))
    (h : DerivesT W tr Δ (.eval σ e v) n) : ∃ u : Lvl, W.level j = some u ∧ v = .sort (u.under σ) := by
  cases h with
  | sort hn' hu hv _ => rw [hn] at hn'; cases hn'; exact ⟨_, hu, hv⟩
  | _ => simp_all

/-- **Two evaluations of one fragment occurrence under linked environments are
a closure link** when the cells' links are. An application unfolds into its
β runs: the function cells' closure link gives one λ, whose body, a bound
variable or a λ, is evaluated under the captures pushed with the linked
arguments. -/
theorem ClosLinked.sameOcc {σ σ' : CEnv} {e : Std.U32} {c c' : CVal} {ps sc ps' sc'} {n n' : Nat}
    {S : Finset Nat} {Sf : Nat → Finset Nat} (hfo : FragOcc W e) (hs : σ.subst = σ'.subst)
    (hcells : ∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome))
    (hlinks : ∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
      ProvT W tr Δ arg M c₀ c₀' (Sf i) ∧ P c₀ c₀' (Sf i))
    (hcl : ∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
      ClosLinked W tr Δ arg M P c₀ c₀' (Sf i))
    (hSf : ∀ i, Mentions W e i → Sf i ⊆ S)
    (he : DerivesT W tr (Δ.rescope ps sc) (.eval σ e c) n) (he' : DerivesT W tr (Δ.rescope ps' sc') (.eval σ' e c') n') :
    ClosLinked W tr Δ arg M P c c' (insert n (insert n' S)) := by
  have hS : S ⊆ insert n (insert n' S) := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have bound_case : ∀ i, W.node e = some (.Bound i) → ClosLinked W tr Δ arg M P c c' (insert n (insert n' S)) :=
    fun i hn => (hcl _ _ _ (Mentions.bound hn) (he.evalBound_inv hn) (he'.evalBound_inv hn)).mono
      ((hSf _ (Mentions.bound hn)).trans hS)
  rcases hfo with hft | hfd
  · cases hft with
    | under hu =>
      cases hu with
      | bound hn => exact bound_case _ hn
      | @lam _ d b hn hd hb =>
        obtain ⟨σ₀, hag, rfl⟩ := he.evalLam_inv hn
        obtain ⟨σ₀', hag', rfl⟩ := he'.evalLam_inv hn
        have hm : ∀ i, ClosureMentions W d b i → Mentions W e i :=
          fun i hi => hi.elim (Mentions.lamD hn) (Mentions.lamB hn)
        refine .lam (Sf := Sf) hd hb (hag.1.symm.trans (hs.trans hag'.1)) (fun i hi => ?_)
          (fun i hi => (hSf i (hm i hi)).trans hS) (fun i c₀ c₀' hi h h' => ?_) (fun i c₀ c₀' hi h h' => ?_)
        · rw [← hag.2 i (hm i hi), ← hag'.2 i (hm i hi)]; exact hcells i (hm i hi)
        · rw [← hag.2 i (hm i hi)] at h; rw [← hag'.2 i (hm i hi)] at h'
          exact hlinks i c₀ c₀' (hm i hi) h h'
        · rw [← hag.2 i (hm i hi)] at h; rw [← hag'.2 i (hm i hi)] at h'
          exact hcl i c₀ c₀' (hm i hi) h h'
    | @app f a i j hn hf ha =>
      obtain ⟨G, A, rf, rx, ra, -, -, -, hG, hA, hap⟩ := he.app_inv hn
      obtain ⟨G', A', rf', rx', ra', -, -, -, hG', hA', hap'⟩ := he'.app_inv hn
      have hmf : Mentions W e i.val := Mentions.appF hn (Mentions.bound hf)
      have hma : Mentions W e j.val := Mentions.appA hn (Mentions.bound ha)
      have hGc := hG.evalBound_inv hf
      have hG'c := hG'.evalBound_inv hf
      have hAc := hA.evalBound_inv ha
      have hA'c := hA'.evalBound_inv ha
      obtain ⟨hpA, hPA⟩ := hlinks _ _ _ hma hAc hA'c
      have hclA := hcl _ _ _ hma hAc hA'c
      have hSa : Sf j.val ⊆ insert n (insert n' S) := (hSf _ hma).trans hS
      have hSg : Sf i.val ⊆ insert n (insert n' S) := (hSf _ hmf).trans hS
      cases hcl _ _ _ hmf hGc hG'c with
      | other hx => exact .other (hap.apply_not_lam hx)
      | @lam d₀ b₀ σG σG' _ SG hd₀ hb₀ hsG hcG hSG hlG hclG =>
        obtain ⟨rb, -, hbody⟩ := hap.apply_lam_inv
        obtain ⟨rb', -, hbody'⟩ := hap'.apply_lam_inv
        cases hb₀ with
        | @bound _ k hk =>
          have hc := hbody.evalBound_inv hk
          have hc' := hbody'.evalBound_inv hk
          have hmk : Mentions W b₀ k.val := Mentions.bound hk
          cases hkv : k.val with
          | zero =>
            rw [hkv, CEnv.cell_push_zero] at hc hc'
            cases hc; cases hc'
            exact hclA.mono hSa
          | succ m =>
            rw [hkv, CEnv.cell_push_succ] at hc hc'
            have hcm : ClosureMentions W d₀ b₀ m := Or.inr (hkv ▸ hmk)
            exact (hclG m c c' hcm hc hc').mono ((hSG m hcm).trans hSg)
        | @lam _ d₁ b₁ hn₁ hd₁ hb₁ =>
          obtain ⟨σ₁, hag, rfl⟩ := hbody.evalLam_inv hn₁
          obtain ⟨σ₁', hag', rfl⟩ := hbody'.evalLam_inv hn₁
          have hm₀ : ∀ l, ClosureMentions W d₁ b₁ l → Mentions W b₀ l :=
            fun l hl => hl.elim (Mentions.lamD hn₁) (Mentions.lamB hn₁)
          let Sf' : Nat → Finset Nat := fun l => match l with
            | 0 => Sf j.val
            | m + 1 => SG m
          have hsub : σ₁.subst = σ₁'.subst := by
            have h₁ := hag.1; have h₂ := hag'.1
            simp only [CEnv.subst_push] at h₁ h₂
            rw [← h₁, ← h₂]; exact hsG
          refine .lam (Sf := Sf') hd₁ hb₁ hsub (fun l hl => ?_) (fun l hl => ?_) (fun l c₀ c₀' hl h h' => ?_)
            (fun l c₀ c₀' hl h h' => ?_)
          · rw [← hag.2 l (hm₀ l hl), ← hag'.2 l (hm₀ l hl)]
            cases l with
            | zero => simp
            | succ m => simpa [CEnv.cell_push_succ] using hcG m (Or.inr (hm₀ _ hl))
          · cases l with
            | zero => exact hSa
            | succ m => exact (hSG m (Or.inr (hm₀ _ hl))).trans hSg
          · rw [← hag.2 l (hm₀ l hl)] at h; rw [← hag'.2 l (hm₀ l hl)] at h'
            cases l with
            | zero =>
              simp only [CEnv.cell_push_zero, Option.some.injEq] at h h'
              subst h h'; exact ⟨hpA, hPA⟩
            | succ m =>
              simp only [CEnv.cell_push_succ] at h h'
              exact hlG m c₀ c₀' (Or.inr (hm₀ _ hl)) h h'
          · rw [← hag.2 l (hm₀ l hl)] at h; rw [← hag'.2 l (hm₀ l hl)] at h'
            cases l with
            | zero =>
              simp only [CEnv.cell_push_zero, Option.some.injEq] at h h'
              subst h h'; exact hclA
            | succ m =>
              simp only [CEnv.cell_push_succ] at h h'
              exact hclG m c₀ c₀' (Or.inr (hm₀ _ hl)) h h'
  · cases hfd with
    | bound hn => exact bound_case _ hn
    | sort hn =>
      obtain ⟨u, -, rfl⟩ := he.evalSort_inv hn
      exact .other (by simp [IsLam])

/-- **Every recorded link is a closure link** of its own recorded links. -/
theorem ProvT.closLinked {x y S} (h : ProvT W tr Δ arg M x y S) :
    ClosLinked W tr Δ arg M (fun _ _ _ => True) x y S := by
  induction h with
  | refl hc hf hv => exact ClosLinked.refl (fun _ _ _ _ => trivial) hv hc hf
  | variant _ hv ih => exact ih.variant (fun _ _ _ _ _ _ _ => trivial) hv
  | variantL _ hv ih => exact ih.variantL (fun _ _ _ _ _ _ _ => trivial) hv
  | binder _ _ _ => exact .other (by simp [IsLam, CVal.rigidVar])
  | sameOcc hfo _ hs hcells hlinks hSf he he' ih =>
    exact ClosLinked.sameOcc hfo hs hcells (fun i c₀ c₀' hm h h' => ⟨hlinks i c₀ c₀' hm h h', trivial⟩) ih hSf
      he he'

end ClosLink

end Kernel.Proof.Nbe
