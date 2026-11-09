import Proof.Inductive.IndependentPositive
import Proof.Spec.BlockAccessibility
import ConLeche.Verify.Denote.Lemmas
import ConLeche.Verify.Denote.Shift

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (mentionsLocal)

/-! ## Readings that avoid locals -/

theorem mentionsLocal_instantiate1 {i d : Nat} (hid : i ≠ d) (ty : ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (k : Nat), mentionsLocal i (e.instantiate1 (.fvar d ty) k) = mentionsLocal i e := by
  intro e
  induction e with
  | bvar j =>
    intro k
    simp only [ConLeche.Expr.instantiate1]
    split
    · simp [mentionsLocal, hid]
    · split <;> simp [mentionsLocal]
  | fvar => intro k; rfl
  | sort => intro k; rfl
  | const => intro k; rfl
  | lit => intro k; rfl
  | app f a ihf iha => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, ihf, iha]
  | lam t b iht ihb => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, iht, ihb]
  | forallE t b iht ihb => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, iht, ihv, ihb]
  | proj s j e ih => intro k; simp [ConLeche.Expr.instantiate1, mentionsLocal, ih]

theorem noBVar_projNV' {P : Nat → Prop} : ∀ (k : Nat) {e : Term}, NoBVar P e → NoBVar P (projNV k e)
  | 0, _, h => h
  | k + 1, _, h => noBVar_projNV' (P := P) k (e := .snd _) h

/-- **A reading avoids the positions of the locals its expression does not mention**: at depth `d`, a level in `S` is never mentioned, so its position `d - 1 - level` is absent from the reading. -/
theorem denote_noBVar {acval : Name → (Name → Nat) → Term} {env : Env} {φ : Name → Nat}
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) {S : Nat → Prop} :
    ∀ (d : Nat) (e : ConLeche.Expr) {ea : Term}, e.fvarsBelow d → (∀ i, S i → i < d) →
      (∀ i, S i → mentionsLocal i e = false) →
      denote acval env φ d e = some ea → NoBVar (fun p => p < d ∧ S (d - 1 - p)) ea := by
  intro d e
  induction d, e using denote.induct (env := env) with
  | case1 d u =>
    intro ea _ _ _ h
    rw [denote] at h
    cases h; trivial
  | case2 d idx ty =>
    intro ea hws _ hm h
    rw [denote] at h
    cases h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    rintro ⟨-, hS⟩
    have := hm _ hS
    simp only [mentionsLocal] at this
    rw [show d - 1 - (d - 1 - idx) = idx by omega] at this
    simp at this
  | case3 d n us ci hf hlen =>
    intro ea _ _ _ h
    rw [denote, hf] at h
    dsimp only at h
    rw [ite_eq_left hlen] at h
    cases h
    exact NoBVar_of_bvarsBelow (hcl _ _) fun _ _ => Nat.zero_le _
  | case4 d n us ci hf hlen =>
    intro ea _ _ _ h
    rw [denote, hf] at h
    dsimp only at h
    rw [ite_eq_right hlen] at h
    exact nomatch h
  | case5 d n us hf =>
    intro ea _ _ _ h
    rw [denote, hf] at h
    exact nomatch h
  | case6 d ty body ihty ihbody =>
    intro ea hws hS hm h
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denote_forallE_inv h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    refine ⟨ihty hws.1 hS (fun i hi => (hm i hi).1) hta, ?_⟩
    have hb := ihbody (ConLeche.Expr.fvarsBelow_instantiate1 0 hws.2) (fun i hi => by have := hS i hi; omega)
      (fun i hi => by
        rw [mentionsLocal_instantiate1 (by have := hS i hi; omega)]; exact (hm i hi).2) hba
    refine NoBVar.mono (fun p hp => ?_) hb
    cases p with
    | zero => exact hp.elim
    | succ p => exact ⟨by have := hp.1; omega, by have := hp.2; rwa [show d + 1 - 1 - (p + 1) = d - 1 - p by omega]⟩
  | case7 d ty body ihty ihbody =>
    intro ea hws hS hm h
    rw [denote] at h
    rcases hta : denote acval env φ d ty with _ | ta
    · rw [hta] at h; exact nomatch h
    rw [hta] at h
    rcases hba : denote acval env φ (d + 1) (body.instantiate1 (.fvar d ty)) with _ | ba
    · rw [hba] at h; exact nomatch h
    rw [hba] at h
    cases h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    refine ⟨ihty hws.1 hS (fun i hi => (hm i hi).1) hta, ?_⟩
    have hb := ihbody (ConLeche.Expr.fvarsBelow_instantiate1 0 hws.2) (fun i hi => by have := hS i hi; omega)
      (fun i hi => by
        rw [mentionsLocal_instantiate1 (by have := hS i hi; omega)]; exact (hm i hi).2) hba
    refine NoBVar.mono (fun p hp => ?_) hb
    cases p with
    | zero => exact hp.elim
    | succ p => exact ⟨by have := hp.1; omega, by have := hp.2; rwa [show d + 1 - 1 - (p + 1) = d - 1 - p by omega]⟩
  | case8 d fe a ihf iha =>
    intro ea hws hS hm h
    rw [denote] at h
    rcases hfa : denote acval env φ d fe with _ | fa
    · rw [hfa] at h; exact nomatch h
    rw [hfa] at h
    rcases haa : denote acval env φ d a with _ | aa
    · rw [haa] at h; exact nomatch h
    rw [haa] at h
    cases h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    exact ⟨ihf hws.1 hS (fun i hi => (hm i hi).1) hfa, iha hws.2 hS (fun i hi => (hm i hi).2) haa⟩
  | case9 d ty val body ihty ihv ihbody =>
    intro ea hws hS hm h
    obtain ⟨-, va, ba, -, hva, hba, rfl⟩ := denote_letE_inv h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hm
    refine ⟨ihv hws.2.1 hS (fun i hi => (hm i hi).1.2) hva, ?_⟩
    have hb := ihbody (ConLeche.Expr.fvarsBelow_instantiate1 0 hws.2.2) (fun i hi => by have := hS i hi; omega)
      (fun i hi => by
        rw [mentionsLocal_instantiate1 (by have := hS i hi; omega)]; exact (hm i hi).2) hba
    refine NoBVar.mono (fun p hp => ?_) hb
    cases p with
    | zero => exact hp.elim
    | succ p => exact ⟨by have := hp.1; omega, by have := hp.2; rwa [show d + 1 - 1 - (p + 1) = d - 1 - p by omega]⟩
  | case10 d sn i e ihe =>
    intro ea hws hS hm h
    rw [denote] at h
    rcases hea : denote acval env φ d e with _ | ea'
    · rw [hea] at h; exact nomatch h
    rw [hea] at h
    simp only [ConLeche.Expr.fvarsBelow] at hws
    simp only [mentionsLocal] at hm
    have hsub := ihe hws hS hm hea
    replace h : (match env.findProj? sn i with
        | some _ => some (projNV (i + 1) ea')
        | none => none) = some ea := h
    cases hfp : env.findProj? sn i with
    | some entry =>
      rw [hfp] at h
      cases h
      exact noBVar_projNV' _ hsub
    | none =>
      rw [hfp] at h
      exact nomatch h
  | case11 d k hsup =>
    intro ea _ _ _ h
    have h0 : denote acval env φ 0 (.lit (.natVal k)) = some ea := by
      rw [denote, ite_eq_left hsup] at h ⊢; exact h
    exact NoBVar_of_bvarsBelow (denote_bvarsBelow hcl 0 _ (by simp [ConLeche.Expr.WScoped]) rfl h0)
      fun _ _ => Nat.zero_le _
  | case12 d k hsup =>
    intro ea _ _ _ h
    rw [denote, ite_eq_right hsup] at h
    exact nomatch h
  | case13 d s hsup =>
    intro ea _ _ _ h
    have h0 : denote acval env φ 0 (.lit (.strVal s)) = some ea := by
      rw [denote, ite_eq_left hsup] at h ⊢; exact h
    exact NoBVar_of_bvarsBelow (denote_bvarsBelow hcl 0 _ (by simp [ConLeche.Expr.WScoped]) rfl h0)
      fun _ _ => Nat.zero_le _
  | case14 d s hsup =>
    intro ea _ _ _ h
    rw [denote, ite_eq_right hsup] at h
    exact nomatch h
  | case15 d x hxs hfv hc hpi hlam happ hlet hproj hnat hstr =>
    intro ea _ _ _ h
    cases x with
    | bvar i => rw [denote.eq_def] at h; exact nomatch h
    | sort u => exact absurd rfl (hxs u)
    | fvar i ty => exact absurd rfl (hfv i ty)
    | const n vs => exact absurd rfl (hc n vs)
    | forallE ty b => exact absurd rfl (hpi ty b)
    | lam ty b => exact absurd rfl (hlam ty b)
    | app fe a => exact absurd rfl (happ fe a)
    | letE ty v b => exact absurd rfl (hlet ty v b)
    | proj sn i e => exact absurd rfl (hproj sn i e)
    | lit l =>
      cases l with
      | natVal k => exact absurd rfl (hnat k)
      | strVal s => exact absurd rfl (hstr s)

/-! ## Syntactic support -/

open Kernel.Proof.Inductive (renameLocals LocalSupport Avoids IndependentPositive FamilyApp occurs Local apps)

theorem mentionsLocal_renameLocals {f : Nat → Nat} {lv : Nat} :
    ∀ (e : ConLeche.Expr), mentionsLocal lv (renameLocals f e) = true → ∃ i, mentionsLocal i e = true ∧ f i = lv := by
  intro e
  induction e with
  | fvar i t _ =>
    intro h
    simp only [renameLocals, mentionsLocal, beq_iff_eq] at h
    exact ⟨i, by simp [mentionsLocal], h.symm⟩
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro h
    simp only [renameLocals, mentionsLocal, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, hf⟩ := iha h; exact ⟨i, by simp [mentionsLocal, hi], hf⟩
    · obtain ⟨i, hi, hf⟩ := ihb h; exact ⟨i, by simp [mentionsLocal, hi], hf⟩
  | letE a v b iha ihv ihb =>
    intro h
    simp only [renameLocals, mentionsLocal, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨i, hi, hf⟩ := iha h; exact ⟨i, by simp [mentionsLocal, hi], hf⟩
    · obtain ⟨i, hi, hf⟩ := ihv h; exact ⟨i, by simp [mentionsLocal, hi], hf⟩
    · obtain ⟨i, hi, hf⟩ := ihb h; exact ⟨i, by simp [mentionsLocal, hi], hf⟩
  | proj n j a ih =>
    intro h
    simp only [renameLocals, mentionsLocal] at h
    obtain ⟨i, hi, hf⟩ := ih h; exact ⟨i, by simp [mentionsLocal, hi], hf⟩
  | bvar | sort | const | lit => intro h; simp [renameLocals, mentionsLocal] at h

theorem _root_.Kernel.Proof.Inductive.LocalSupport.mentions {allowed : List Nat} :
    ∀ {e : ConLeche.Expr}, LocalSupport allowed e → ∀ i, mentionsLocal i e = true → i ∈ allowed := by
  intro e
  induction e with
  | fvar j t _ =>
    intro h i hi
    simp only [mentionsLocal, beq_iff_eq] at hi
    subst hi
    exact h.1
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro h i hi
    simp only [mentionsLocal, Bool.or_eq_true] at hi
    exact hi.elim (iha h.1 i) (ihb h.2 i)
  | letE a v b iha ihv ihb =>
    intro h i hi
    simp only [mentionsLocal, Bool.or_eq_true] at hi
    rcases hi with (hi | hi) | hi
    · exact iha h.1 i hi
    · exact ihv h.2.1 i hi
    · exact ihb h.2.2 i hi
  | proj n j a ih => intro h i hi; exact ih h i hi
  | bvar | sort | const | lit => intro _ i hi; simp [mentionsLocal] at hi

theorem fvarsBelow_of_mentions {d : Nat} :
    ∀ (e : ConLeche.Expr), (∀ i, mentionsLocal i e = true → i < d) → e.fvarsBelow d := by
  intro e
  induction e with
  | fvar j t _ => intro h; exact h j (by simp [mentionsLocal])
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro h
    exact ⟨iha fun i hi => h i (by simp [mentionsLocal, hi]), ihb fun i hi => h i (by simp [mentionsLocal, hi])⟩
  | letE a v b iha ihv ihb =>
    intro h
    exact ⟨iha fun i hi => h i (by simp [mentionsLocal, hi]), ihv fun i hi => h i (by simp [mentionsLocal, hi]),
      ihb fun i hi => h i (by simp [mentionsLocal, hi])⟩
  | proj n j a ih => intro h; exact ih fun i hi => h i (by simp [mentionsLocal, hi])
  | bvar | sort | const | lit => intro _; trivial

theorem mentionsLocal_apps {i : Nat} :
    ∀ (args : List ConLeche.Expr) (f : ConLeche.Expr), mentionsLocal i (apps f args) = false →
      mentionsLocal i f = false ∧ ∀ a ∈ args, mentionsLocal i a = false
  | [], f, h => ⟨h, fun _ ha => nomatch ha⟩
  | a :: args, f, h => by
    obtain ⟨hf, hargs⟩ := mentionsLocal_apps args (.app f a) h
    simp only [mentionsLocal, Bool.or_eq_false_iff] at hf
    exact ⟨hf.1, fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ hf.2) (hargs b)⟩

theorem localSupport_apps {allowed : List Nat} :
    ∀ (args : List ConLeche.Expr) (f : ConLeche.Expr), LocalSupport allowed (apps f args) →
      LocalSupport allowed f ∧ ∀ a ∈ args, LocalSupport allowed a
  | [], f, h => ⟨h, fun _ ha => nomatch ha⟩
  | a :: args, f, h => by
    obtain ⟨hf, hargs⟩ := localSupport_apps args (.app f a) h
    exact ⟨hf.1, fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ hf.2) (hargs b)⟩

theorem localSupport_of_rename {rename : Nat → Nat} (inj : Function.Injective rename) {allowed : List Nat} :
    ∀ {e : ConLeche.Expr}, LocalSupport (allowed.map rename) (renameLocals rename e) → LocalSupport allowed e := by
  intro e
  induction e with
  | fvar j t iht =>
    intro h
    obtain ⟨hj, ht⟩ := h
    obtain ⟨j', hj', hjj⟩ := List.mem_map.mp hj
    exact ⟨inj hjj ▸ hj', iht ht⟩
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro h; exact ⟨iha h.1, ihb h.2⟩
  | letE a v b iha ihv ihb => intro h; exact ⟨iha h.1, ihv h.2.1, ihb h.2.2⟩
  | proj n j a ih => intro h; exact ih h
  | bvar | sort | const | lit => intro _; trivial

/-- A phase's weak-head result mentions only locals of its telescope. -/
theorem interpretation_whnf_support {environment : env.Environment} {parameters : List ConLeche.Name}
    {Γ : List Local} {e w : ConLeche.Expr}
    (h : (Kernel.Proof.Inductive.Checking.interpretation environment parameters).whnf Γ e w) :
    LocalSupport (Γ.map Local.id) w := by
  obtain ⟨rename, -, hw, -⟩ := h
  refine localSupport_of_rename rename.injective ?_
  simpa [List.map_map, Function.comp_def, Kernel.Proof.Inductive.Local.rename] using hw

/-! ## Hole readings of positivity derivations -/

open Kernel.Proof.Inductive (Checking)

/-- The level of a local in a telescope layout. -/
def levelOf (pairs : List (Nat × Nat)) (id : Nat) : Nat := (pairs.lookup id).getD 0

/-- **The hole reading of a field type along its positivity derivation**, at depth `d` with the telescope's locals at the levels `pairs`: a field with no recursive occurrence reads as its reduced type; a Π over a member-free domain reads as the Π of the domain's reading over its body's hole reading, the bound local at level `d`; a member application reads as the member's hole, at level `holeLevel`, applied to its indices' readings. -/
inductive HoleRead (J : Checking) (names : List Name) (nindices : Name → Nat) (levels : List Level)
    (params : List ConLeche.Expr) (avoid : List Nat) (acval : Name → (Name → Nat) → Term) (env : Env)
    (φ : Name → Nat) (holeLevel : Name → Nat) :
    List (Nat × Nat) → Nat → List Local → ConLeche.Expr → Bool → Term → Prop
  | absent {pairs d Γ e w T} : J.whnf Γ e w → occurs names w = false → Avoids avoid w →
      denote acval env φ d (renameLocals (levelOf pairs) w) = some T →
      HoleRead J names nindices levels params avoid acval env φ holeLevel pairs d Γ e false T
  | function {pairs d Γ e a b x recursive A B} : J.whnf Γ e (.forallE a b) → occurs names a = false →
      Avoids avoid a → x.type = a → x.id ∉ Γ.map Local.id →
      denote acval env φ d (renameLocals (levelOf pairs) a) = some A →
      HoleRead J names nindices levels params avoid acval env φ holeLevel ((x.id, d) :: pairs) (d + 1)
        (Γ ++ [x]) (b.instantiate1 x.expr) recursive B →
      HoleRead J names nindices levels params avoid acval env φ holeLevel pairs d Γ e recursive (.pi A B)
  | family {pairs d Γ e w n is ts} : J.whnf Γ e w → FamilyApp names nindices levels params w n is →
      Avoids avoid w →
      List.Forall₂ (fun i t => denote acval env φ d (renameLocals (levelOf pairs) i) = some t) is ts →
      HoleRead J names nindices levels params avoid acval env φ holeLevel pairs d Γ e true
        (Term.mkAppN (.bvar (d - 1 - holeLevel n)) ts)

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, R x y
  | _, _, .nil, _, h => nomatch h
  | x :: _, _ :: _, .cons hxy rest, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self .., hxy⟩
    · obtain ⟨x', hx', hr⟩ := forall₂_mem_right rest h
      exact ⟨x', List.mem_cons_of_mem _ hx', hr⟩

/-- A supported expression avoiding the locals at the levels `S` reads without their positions. -/
theorem read_noBVar {acval : Name → (Name → Nat) → Term} {env : Env} {φ : Name → Nat}
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) {pairs : List (Nat × Nat)} {d : Nat} {Γ : List Local}
    {avoid : List Nat} {S : Nat → Prop}
    (hlook : ∀ x ∈ Γ, ∃ lv, pairs.lookup x.id = some lv ∧ lv < d)
    (havoid : ∀ x ∈ Γ, ∀ lv, pairs.lookup x.id = some lv → S lv → x.id ∈ avoid)
    (hS : ∀ lv, S lv → lv < d) {e : ConLeche.Expr} (hsup : LocalSupport (Γ.map Local.id) e)
    (hav : Avoids avoid e) {T : Term} (hT : denote acval env φ d (renameLocals (levelOf pairs) e) = some T) :
    NoBVar (fun p => p < d ∧ S (d - 1 - p)) T := by
  have hlv : ∀ i, mentionsLocal i e = true → ∃ x ∈ Γ, x.id = i ∧ pairs.lookup i = some (levelOf pairs i) ∧
      levelOf pairs i < d := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hsup.mentions i hi)
    obtain ⟨lv, hl, hlt⟩ := hlook x hx
    exact ⟨x, hx, rfl, by simp [levelOf, hl], by simpa [levelOf, hl] using hlt⟩
  refine denote_noBVar hcl d _ (fvarsBelow_of_mentions _ fun lv hm => ?_) hS (fun lv hSl => ?_) hT
  · obtain ⟨i, hi, rfl⟩ := mentionsLocal_renameLocals e hm
    obtain ⟨x, hx, -, -, hlt⟩ := hlv i hi
    exact hlt
  · cases hm : mentionsLocal lv (renameLocals (levelOf pairs) e)
    · rfl
    · obtain ⟨i, hi, rfl⟩ := mentionsLocal_renameLocals e hm
      obtain ⟨x, hx, rfl, hl, -⟩ := hlv i hi
      rw [hav _ (havoid x hx _ hl hSl)] at hi
      exact absurd hi (by decide)

/-- **A hole reading has the positive field shape**: a recursive field's reading is a positive Π ending in a member hole at its full arity, any other field's reading reads no hole, and neither reads an avoided local. -/
theorem HoleRead.shape {environment : env.Environment} {parameters : List Name} {names : List Name}
    {nindices : Name → Nat} {levels : List Level} {params : List ConLeche.Expr} {avoid : List Nat}
    {acval : Name → (Name → Nat) → Term} {env : Env} {φ : Name → Nat} {holeLevel : Name → Nat}
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) {S : Nat → Prop}
    {pairs : List (Nat × Nat)} {d : Nat} {Γ : List Local} {e : ConLeche.Expr} {r : Bool} {T : Term}
    (h : HoleRead (Checking.interpretation environment parameters) names nindices levels params avoid
      acval env φ holeLevel pairs d Γ e r T) :
    (∀ x ∈ Γ, ∃ lv, pairs.lookup x.id = some lv ∧ lv < d) →
    (∀ x ∈ Γ, ∀ lv, pairs.lookup x.id = some lv → S lv → x.id ∈ avoid) →
    (∀ lv, S lv → lv < d) →
    ∀ {P : Nat → Prop}, (∀ p, P p → p < d ∧ S (d - 1 - p)) →
    ∀ {Q : Nat → Nat → Prop}, (∀ n ∈ names, holeLevel n < d ∧ Q (d - 1 - holeLevel n) (nindices n)) →
      (r = true → HolePi P Q T) ∧ (r = false → NoBVar P T) := by
  induction h with
  | @absent pairs d Γ e w T hw _ hav hT =>
    intro hlook havoid hS P hP Q _
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    exact NoBVar.mono hP (read_noBVar hcl hlook havoid hS (interpretation_whnf_support hw) hav hT)
  | @function pairs d Γ e a b x recursive A B hw _ hav _ hfresh hA _ ih =>
    intro hlook havoid hS P hP Q hQ
    have hsupA : LocalSupport (Γ.map Local.id) a := (interpretation_whnf_support hw).1
    have hNA : NoBVar P A := NoBVar.mono hP (read_noBVar hcl hlook havoid hS hsupA hav hA)
    have hne : ∀ y ∈ Γ, y.id ≠ x.id := fun y hy heq => hfresh (heq ▸ List.mem_map_of_mem hy)
    have hlook' : ∀ y ∈ Γ ++ [x], ∃ lv, ((x.id, d) :: pairs).lookup y.id = some lv ∧ lv < d + 1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨lv, hl, hlt⟩ := hlook y hy
        have hb : (y.id == x.id) = false := by simp [hne y hy]
        exact ⟨lv, by simp [List.lookup, hb, hl], by omega⟩
      · obtain rfl := List.mem_singleton.mp hy
        exact ⟨d, by simp [List.lookup], by omega⟩
    have havoid' : ∀ y ∈ Γ ++ [x], ∀ lv, ((x.id, d) :: pairs).lookup y.id = some lv → S lv → y.id ∈ avoid := by
      intro y hy lv hl hSl
      rcases List.mem_append.mp hy with hy | hy
      · have hb : (y.id == x.id) = false := by simp [hne y hy]
        exact havoid y hy lv (by simpa [List.lookup, hb] using hl) hSl
      · obtain rfl := List.mem_singleton.mp hy
        simp [List.lookup] at hl
        subst hl
        exact absurd (hS _ hSl) (Nat.lt_irrefl _)
    have hP' : ∀ p, shiftP P p → p < d + 1 ∧ S (d + 1 - 1 - p) := by
      intro p hp
      cases p with
      | zero => exact hp.elim
      | succ p =>
        obtain ⟨h1, h2⟩ := hP p hp
        exact ⟨by omega, by rwa [show d + 1 - 1 - (p + 1) = d - 1 - p by omega]⟩
    have hQ' : ∀ n ∈ names, holeLevel n < d + 1 ∧ shiftQ Q (d + 1 - 1 - holeLevel n) (nindices n) := by
      intro n hn
      obtain ⟨hlt, hq⟩ := hQ n hn
      refine ⟨by omega, ?_⟩
      rw [show d + 1 - 1 - holeLevel n = (d - 1 - holeLevel n) + 1 by omega]
      exact hq
    obtain ⟨hrec, hord⟩ := ih hlook' havoid' (fun lv h => by have := hS lv h; omega) hP' hQ'
    exact ⟨fun hr => .pi hNA (hrec hr), fun hr => ⟨hNA, hord hr⟩⟩
  | @family pairs d Γ e w n is ts hw happ hav hts =>
    intro hlook havoid hS P hP Q hQ
    refine ⟨fun _ => ?_, (fun h => nomatch h)⟩
    obtain ⟨hn, hlen, rfl, -⟩ := happ
    have hsup := (localSupport_apps _ _ (interpretation_whnf_support hw)).2
    have hm : ∀ i ∈ avoid, ∀ a ∈ params ++ is, mentionsLocal i a = false :=
      fun i hi => (mentionsLocal_apps _ _ (hav i hi)).2
    refine .hole (by rw [← hts.length_eq, hlen]; exact (hQ n hn).2) fun t ht => ?_
    obtain ⟨i, hi, hit⟩ := forall₂_mem_right hts ht
    exact NoBVar.mono hP (read_noBVar hcl hlook havoid hS (hsup i (List.mem_append_right _ hi))
      (fun j hj => hm j hj i (List.mem_append_right _ hi)) hit)

end Kernel.Proof.ModelConstruction
