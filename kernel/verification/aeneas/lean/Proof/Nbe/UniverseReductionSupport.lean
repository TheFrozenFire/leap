import Proof.Nbe.UniverseDeclarationSupport

/-! Syntactic universe support follows the supplied evaluator and reduction derivations. Runtime values retain supported captures; inferred lambda-type codes are tracked separately from evaluated arguments. -/

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Syntax without term-level locals, with constant universe leaves under its capture. -/
def ClosedUniverse (W : World) (σ : CEnv) (e : U32) : Prop :=
  TermScoped W 0 e ∧ UniverseUnder W σ e

namespace ClosedUniverse

theorem push {W σ e a} (h : ClosedUniverse W σ e) : ClosedUniverse W (σ.push a) e := h

theorem agree {W σ σ' e} (h : ClosedUniverse W σ e) (same : σ.subst = σ'.subst) :
    ClosedUniverse W σ' e := ⟨h.1, h.2.agree same⟩

theorem app_inv {W σ e f a} (h : ClosedUniverse W σ e) (hn : W.node e = some (.App f a)) :
    ClosedUniverse W σ f ∧ ClosedUniverse W σ a :=
  ⟨⟨h.1.sub hn (by simp [nodeChildren]), (h.2.app_inv hn).1⟩,
   ⟨h.1.sub hn (by simp [nodeChildren]), (h.2.app_inv hn).2⟩⟩

theorem lam_inv {W σ e d b} (h : ClosedUniverse W σ e) (hn : W.node e = some (.Lam d b)) :
    ClosedUniverse W σ d ∧ ClosedUniverse W σ b :=
  ⟨⟨h.1.sub hn (by simp [nodeChildren]), (h.2.lam_inv hn).1⟩,
   ⟨h.1.sub hn (by simp [nodeChildren]), (h.2.lam_inv hn).2⟩⟩

theorem pi_inv {W σ e d b} (h : ClosedUniverse W σ e) (hn : W.node e = some (.Pi d b)) :
    ClosedUniverse W σ d ∧ ClosedUniverse W σ b :=
  ⟨⟨h.1.sub hn (by simp [nodeChildren]), (h.2.pi_inv hn).1⟩,
   ⟨h.1.sub hn (by simp [nodeChildren]), (h.2.pi_inv hn).2⟩⟩

theorem let_inv {W σ e t v b} (h : ClosedUniverse W σ e) (hn : W.node e = some (.Let t v b)) :
    ClosedUniverse W σ t ∧ ClosedUniverse W σ v ∧ ClosedUniverse W σ b :=
  ⟨⟨h.1.sub hn (by simp [nodeChildren]), (h.2.let_inv hn).1⟩,
   ⟨h.1.sub hn (by simp [nodeChildren]), (h.2.let_inv hn).2.1⟩,
   ⟨h.1.sub hn (by simp [nodeChildren]), (h.2.let_inv hn).2.2⟩⟩

theorem proj_inv {W σ e n i s} (h : ClosedUniverse W σ e) (hn : W.node e = some (.Proj n i s)) :
    ClosedUniverse W σ s := ⟨h.1.sub hn (by simp [nodeChildren]), h.2.proj_inv hn⟩

end ClosedUniverse

/-- Runtime codes retain constant universe arguments and local-free closure syntax. Rigid types are included because type-directed iota and eta inspect them. -/
inductive RuntimeUniverse (W : World) : CVal → Prop
  | rigid {k ty es} : RuntimeUniverse W ty → (∀ a, .app a ∈ es → RuntimeUniverse W a) →
      RuntimeUniverse W (.neutral (.rigid k ty) es)
  | constant {n us c es} : (∀ u ∈ us, u.Constant) → (∀ a, .app a ∈ es → RuntimeUniverse W a) →
      RuntimeUniverse W (.neutral (.const n us c) es)
  | lam {d σ b} : ClosedUniverse W σ d → ClosedUniverse W σ b →
      (∀ i a, (Mentions W d i ∨ Mentions W b (i + 1)) → σ.cell i = some a → RuntimeUniverse W a) →
      RuntimeUniverse W (.lam d σ b)
  | pi {d σ b} : ClosedUniverse W σ d → ClosedUniverse W σ b →
      (∀ i a, (Mentions W d i ∨ Mentions W b (i + 1)) → σ.cell i = some a → RuntimeUniverse W a) →
      RuntimeUniverse W (.pi d σ b)
  | sort {u} : u.Constant → RuntimeUniverse W (.sort u)
  | nat {n} : RuntimeUniverse W (.nat n)
  | str {e} : RuntimeUniverse W (.str e)
  | unused : RuntimeUniverse W .unused

/-- Inferred function types also retain their checked body syntax and runtime captures. They are type codes, distinct from evaluated argument values. -/
inductive TypeUniverse (W : World) : CVal → Prop
  | value {v} : RuntimeUniverse W v → TypeUniverse W v
  | lamType {d σ b} : RuntimeUniverse W d → ClosedUniverse W σ b →
      (∀ i a, Mentions W b (i + 1) → σ.cell i = some a → RuntimeUniverse W a) →
      TypeUniverse W (.lamType d σ b)

/-- Observed captured values have runtime universe support. -/
def EnvUniverse (W : World) (mentions : Nat → Prop) (σ : CEnv) : Prop :=
  ∀ i a, mentions i → σ.cell i = some a → RuntimeUniverse W a

/-- Runtime universe support of each spine argument. -/
def ElimsUniverse (W : World) (es : List CElim) : Prop :=
  ∀ a, .app a ∈ es → RuntimeUniverse W a

namespace EnvUniverse

theorem mono {W m m' σ} (h : EnvUniverse W m σ) (hm : ∀ i, m' i → m i) : EnvUniverse W m' σ :=
  fun i a hi ha => h i a (hm i hi) ha

theorem push {W m σ a} (h : EnvUniverse W (fun i => m (i + 1)) σ) (ha : RuntimeUniverse W a) :
    EnvUniverse W m (σ.push a) := by
  intro i v hi hv
  cases i with
  | zero => cases hv; exact ha
  | succ i => exact h i v hi hv

theorem root {W parameters levels m} : EnvUniverse W m (CEnv.root parameters levels) := by
  intro i a hi ha
  simp [CEnv.root, CEnv.cell, CEnv.cells] at ha

theorem agree {W e σ σ' m} (h : EnvUniverse W (Mentions W e) σ)
    (same : Agree W e σ σ') (hm : ∀ i, m i → Mentions W e i) : EnvUniverse W m σ' :=
  fun i a hi ha => h i a (hm i hi) ((same.2 i (hm i hi)).trans ha)

end EnvUniverse

namespace RuntimeUniverse

theorem neutral_inv {W h es} (hU : RuntimeUniverse W (.neutral h es)) :
    RuntimeUniverse W (.neutral h []) ∧ ElimsUniverse W es := by
  cases hU with
  | rigid ht he => exact ⟨.rigid ht (by simp), he⟩
  | constant hu he => exact ⟨.constant hu (by simp), he⟩

theorem of_neutral {W h es} (hh : RuntimeUniverse W (.neutral h [])) (he : ElimsUniverse W es) :
    RuntimeUniverse W (.neutral h es) := by
  cases hh with
  | rigid ht _ => exact .rigid ht he
  | constant hu _ => exact .constant hu he

theorem snoc {W c e} (h : RuntimeUniverse W c) (he : ∀ a, e = .app a → RuntimeUniverse W a) :
    RuntimeUniverse W (c.snoc e) := by
  cases c with
  | neutral head es =>
    refine .of_neutral h.neutral_inv.1 fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact h.neutral_inv.2 a ha
    · exact he a (List.mem_singleton.mp ha).symm
  | _ => exact h

theorem rigidVar {W k D} (h : RuntimeUniverse W D) : RuntimeUniverse W (.rigidVar k D) :=
  .rigid h (by simp)

theorem named {W n us v} (h : W.Named n us v) (hu : ∀ u ∈ us, u.Constant) : RuntimeUniverse W v := by
  obtain ⟨c, _, rfl⟩ := h
  exact .constant hu (by simp)

theorem constant_levels {W n us c es} (h : RuntimeUniverse W (.neutral (.const n us c) es)) :
    ∀ u ∈ us, u.Constant := by cases h with | constant hu _ => exact hu

theorem sort_inv {W u} (h : RuntimeUniverse W (.sort u)) : u.Constant := by cases h; assumption

theorem lam_env {W d σ b} (h : RuntimeUniverse W (.lam d σ b)) :
    EnvUniverse W (fun i => Mentions W d i ∨ Mentions W b (i + 1)) σ := by cases h; assumption

theorem pi_env {W d σ b} (h : RuntimeUniverse W (.pi d σ b)) :
    EnvUniverse W (fun i => Mentions W d i ∨ Mentions W b (i + 1)) σ := by cases h; assumption

theorem lam_syntax {W d σ b} (h : RuntimeUniverse W (.lam d σ b)) :
    ClosedUniverse W σ d ∧ ClosedUniverse W σ b := by cases h; constructor <;> assumption

theorem pi_syntax {W d σ b} (h : RuntimeUniverse W (.pi d σ b)) :
    ClosedUniverse W σ d ∧ ClosedUniverse W σ b := by cases h; constructor <;> assumption

theorem lam_of {W e d b σ σ'} (hn : W.node e = some (.Lam d b))
    (same : Agree W e σ σ') (hs : ClosedUniverse W σ e) (he : EnvUniverse W (Mentions W e) σ) :
    RuntimeUniverse W (.lam d σ' b) :=
  .lam ((hs.lam_inv hn).1.agree same.1) ((hs.lam_inv hn).2.agree same.1)
    (he.agree same fun _ hi => hi.elim (.lamD hn) (.lamB hn))

theorem pi_of {W e d b σ σ'} (hn : W.node e = some (.Pi d b))
    (same : Agree W e σ σ') (hs : ClosedUniverse W σ e) (he : EnvUniverse W (Mentions W e) σ) :
    RuntimeUniverse W (.pi d σ' b) :=
  .pi ((hs.pi_inv hn).1.agree same.1) ((hs.pi_inv hn).2.agree same.1)
    (he.agree same fun _ hi => hi.elim (.piD hn) (.piB hn))

theorem lamType_of {W e d b σ σ' D} (hn : W.node e = some (.Lam d b))
    (same : Agree W e σ σ') (hs : ClosedUniverse W σ e) (he : EnvUniverse W (Mentions W e) σ)
    (hD : RuntimeUniverse W D) : TypeUniverse W (.lamType D σ' b) :=
  .lamType hD ((hs.lam_inv hn).2.agree same.1) (he.agree same fun _ hi => .lamB hn hi)

theorem lamType_of_lam {W d σ b D} (h : RuntimeUniverse W (.lam d σ b)) (hD : RuntimeUniverse W D) :
    TypeUniverse W (.lamType D σ b) :=
  .lamType hD h.lam_syntax.2 (h.lam_env.mono fun _ => Or.inr)

theorem natCtor {W k c} (h : NatCtor W k c) : RuntimeUniverse W c := by
  cases k with
  | zero => obtain ⟨z, _, hz⟩ := h; exact .named hz (by simp)
  | succ k =>
    obtain ⟨s, cl, _, _, rfl⟩ := h
    exact .constant (by simp) fun a ha => by simp at ha; subst ha; exact .nat

theorem native {W op x y r} (h : NativeResult W op x y r) : RuntimeUniverse W r := by
  cases op <;> simp only [NativeResult] at h
  case ShiftLeft => rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact .nat
  all_goals first
    | (subst h; exact .nat)
    | (obtain ⟨_, rfl⟩ := h; exact .nat)
    | (obtain ⟨k, _, hk⟩ := h; exact .named hk (by simp))

/-- Class variation retains runtime universe support and fixed rigid type codes. -/
theorem tagVariant {W v v'} (supported : RuntimeUniverse W v)
    (variant : TagVariant W.ClassFits v v') : RuntimeUniverse W v' := by
  induction supported generalizing v' with
  | rigid ht he iht ihe =>
    obtain ⟨head, spine, rfl, relatedHead, relatedSpine⟩ := variant.neutral_inv
    cases relatedHead
    refine .rigid ht fun a' ha' => ?_
    obtain ⟨a, ha, related⟩ := CElim.TagVariants.app_rev relatedSpine a' ha'
    exact ihe a ha related
  | constant hu he ihe =>
    obtain ⟨head, spine, rfl, relatedHead, relatedSpine⟩ := variant.neutral_inv
    cases relatedHead
    refine .constant hu fun a' ha' => ?_
    obtain ⟨a, ha, related⟩ := CElim.TagVariants.app_rev relatedSpine a' ha'
    exact ihe a ha related
  | lam hd hb he ihe =>
    cases variant with
    | lam captures =>
      refine .lam (hd.agree (CEnv.TagVariant.subst_eq captures)) (hb.agree (CEnv.TagVariant.subst_eq captures)) fun i a' hi ha' => ?_
      obtain ⟨a, ha, related⟩ := CEnv.TagVariant.cell_rev captures ha'
      exact ihe i a hi ha related
  | pi hd hb he ihe =>
    cases variant with
    | pi captures =>
      refine .pi (hd.agree (CEnv.TagVariant.subst_eq captures)) (hb.agree (CEnv.TagVariant.subst_eq captures)) fun i a' hi ha' => ?_
      obtain ⟨a, ha, related⟩ := CEnv.TagVariant.cell_rev captures ha'
      exact ihe i a hi ha related
  | sort hu => cases variant; exact .sort hu
  | nat => cases variant; exact .nat
  | str => cases variant; exact .str
  | unused => cases variant; exact .unused

theorem universeVal {W v} (h : RuntimeUniverse W v) : UniverseVal W v := by
  induction h with
  | rigid _ he _ ihe => exact .neutral trivial ihe
  | constant hu he ihe => exact .neutral hu ihe
  | lam hd hb he ihe => exact .lam hd.2 hb.2 ihe
  | pi hd hb he ihe => exact .pi hd.2 hb.2 ihe
  | sort hu => exact .sort hu
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused

end RuntimeUniverse

namespace TypeUniverse

/-- Inferred type support is stable under structural class variation. -/
theorem tagVariant {W v v'} (supported : TypeUniverse W v)
    (variant : TagVariant W.ClassFits v v') : TypeUniverse W v' := by
  cases supported with
  | value h => exact .value (h.tagVariant variant)
  | lamType hd hb he =>
    cases variant with
    | lamType domain captures =>
      refine .lamType (hd.tagVariant domain) (hb.agree (CEnv.TagVariant.subst_eq captures)) fun i a' hi ha' => ?_
      obtain ⟨a, ha, related⟩ := CEnv.TagVariant.cell_rev captures ha'
      exact (he i a hi ha).tagVariant related

theorem neutral_inv {W h es} (hU : TypeUniverse W (.neutral h es)) : RuntimeUniverse W (.neutral h es) := by
  cases hU with | value h => exact h

theorem lam_inv {W d σ b} (h : TypeUniverse W (.lam d σ b)) : RuntimeUniverse W (.lam d σ b) := by
  cases h with | value h => exact h

theorem pi_inv {W d σ b} (h : TypeUniverse W (.pi d σ b)) : RuntimeUniverse W (.pi d σ b) := by
  cases h with | value h => exact h

theorem sort_inv {W u} (h : TypeUniverse W (.sort u)) : u.Constant := by
  cases h with | value h => exact h.sort_inv

theorem whnf {W Δ v r} (run : WhnfD W Δ v r) (preserved : RuntimeUniverse W v → RuntimeUniverse W r)
    (h : TypeUniverse W v) : TypeUniverse W r := by
  cases h with
  | value h => exact .value (preserved h)
  | lamType hd hb he =>
    cases run with
    | whnfRefl => exact .lamType hd hb he
    | whnfStep step rest => cases step

end TypeUniverse

section
variable {W : World}

theorem ElimsUniverse.tail {e : CElim} {es : List CElim} (h : ElimsUniverse W (e :: es)) :
    ElimsUniverse W es := fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem ElimsUniverse.head {a : CVal} {es : List CElim} (h : ElimsUniverse W (.app a :: es)) :
    RuntimeUniverse W a := h a List.mem_cons_self

theorem ElimsUniverse.appElims {args : List CVal} (h : ∀ a ∈ args, RuntimeUniverse W a) :
    ElimsUniverse W (appElims args) := fun a ha => by
  simp only [Kernel.Proof.Nbe.appElims, List.mem_map, CElim.app.injEq] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact h b hb

theorem ElimsUniverse.appArgs : ∀ {es : List CElim} {args : List CVal}, appArgs es = some args →
    ElimsUniverse W es → ∀ a ∈ args, RuntimeUniverse W a
  | [], args, h, _ => by simp [Kernel.Proof.Nbe.appArgs] at h; subst h; simp
  | .app b :: es, args, h, hes => by
    simp only [Kernel.Proof.Nbe.appArgs, Option.map_eq_some_iff] at h
    obtain ⟨rest, hr, rfl⟩ := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hes.head
    · exact ElimsUniverse.appArgs hr hes.tail a ha
  | .proj .. :: _, _, h, _ => by simp [Kernel.Proof.Nbe.appArgs] at h

theorem ElimsUniverse.leading : ∀ {es : List CElim}, ElimsUniverse W es →
    (∀ a ∈ (leadingArgs es).1, RuntimeUniverse W a) ∧ ElimsUniverse W (leadingArgs es).2
  | [], _ => ⟨by simp [leadingArgs], by simp [leadingArgs, ElimsUniverse]⟩
  | .app b :: es, hes => by
    obtain ⟨h₁, h₂⟩ := ElimsUniverse.leading hes.tail
    refine ⟨fun a ha => ?_, by simpa [leadingArgs] using h₂⟩
    simp only [leadingArgs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hes.head
    · exact h₁ a ha
  | .proj .. :: es, hes => ⟨by simp [leadingArgs], by simpa [leadingArgs] using hes⟩


end

/-- Constant levels are closed under the universe operations used by inference. -/
theorem Lvl.Constant.succ {u} (h : Lvl.Constant u) : u.succ.Constant :=
  fun left right => congrArg (· + 1) (h left right)

theorem Lvl.Constant.imax {u v} (hu : Lvl.Constant u) (hv : Lvl.Constant v) : (u.imax v).Constant := by
  intro left right
  simp only [Lvl.imax, hu left right, hv left right]

/-- The source support consumed and produced by supplied evaluation, reduction and type-directed elimination runs. -/
def Form.UniverseOut (W : World) : Form → Prop
  | .eval σ e v => ClosedUniverse W σ e → EnvUniverse W (Mentions W e) σ → RuntimeUniverse W v
  | .apply f a r => RuntimeUniverse W f → RuntimeUniverse W a → RuntimeUniverse W r
  | .applyElims f es r => RuntimeUniverse W f → ElimsUniverse W es → RuntimeUniverse W r
  | .project s _ _ r => RuntimeUniverse W s → RuntimeUniverse W r
  | .strList _ _ r => RuntimeUniverse W r
  | .strCtor _ r => RuntimeUniverse W r
  | .stringType _ _ τ => RuntimeUniverse W τ
  | .whnf v r => RuntimeUniverse W v → RuntimeUniverse W r
  | .step v r => RuntimeUniverse W v → RuntimeUniverse W r
  | .iotaK _ _ _ m m' => RuntimeUniverse W m → RuntimeUniverse W m'
  | .iotaEta _ m m' => RuntimeUniverse W m → RuntimeUniverse W m'
  | .iotaLit m m' => RuntimeUniverse W m → RuntimeUniverse W m'
  | .kCtor _ _ m c => RuntimeUniverse W m → RuntimeUniverse W c
  | .structEta _ m r => RuntimeUniverse W m → RuntimeUniverse W r
  | .etaFields m _ _ _ acc r => RuntimeUniverse W m → RuntimeUniverse W acc → RuntimeUniverse W r
  | .instMany T args R => TypeUniverse W T → (∀ a ∈ args, RuntimeUniverse W a) → TypeUniverse W R
  | .majorPremise _ us pre D => (∀ u ∈ us, u.Constant) → (∀ a ∈ pre, RuntimeUniverse W a) → RuntimeUniverse W D
  | .dom v D => TypeUniverse W v → RuntimeUniverse W D
  | .constType _ us T => (∀ u ∈ us, u.Constant) → RuntimeUniverse W T
  | .headTy _ h τ => RuntimeUniverse W (.neutral h []) → TypeUniverse W τ
  | .infer _ σ e τ => ClosedUniverse W σ e → EnvUniverse W (Mentions W e) σ → TypeUniverse W τ
  | .vtype _ v τ => TypeUniverse W v → TypeUniverse W τ
  | .inst p a τ => TypeUniverse W p → RuntimeUniverse W a → TypeUniverse W τ
  | .spine _ c T es τ => RuntimeUniverse W c → TypeUniverse W T → ElimsUniverse W es → TypeUniverse W τ
  | .projType _ s st _ _ τ => RuntimeUniverse W s → TypeUniverse W st → RuntimeUniverse W τ
  | .projFields s _ _ _ _ T R => RuntimeUniverse W s → TypeUniverse W T → TypeUniverse W R
  | .level T u => TypeUniverse W T → u.Constant
  | _ => True

/-- Supplied runs preserve constant instantiated universes from the installed declarations' source syntax. No typing derivation is synthesized for a reduced result. -/
theorem Derives.universe_support {W Δ f} (support : DeclarationUniverseSupport W) (run : Derives W Δ f) :
    f.UniverseOut W := by
  induction run with
  | bound hn hv => intro _ he; exact he _ _ (.bound hn) hv
  | free hn hl => intro hs _; exact (Nat.not_lt_zero _ (hs.1 _ (.here hn))).elim
  | sort hn hl hv => intro hs _; subst hv; exact .sort (hs.2.sort_inv hn hl)
  | const hn hl hc hv =>
    intro hs _
    subst hv
    exact .constant (fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact hs.2.const_inv hn hl v hv) (by simp)
  | nat => intro _ _; exact .nat
  | str => intro _ _; exact .str
  | lam hn ha => intro hs he; exact .lam_of hn ha hs he
  | pi hn ha => intro hs he; exact .pi_of hn ha hs he
  | app hn hf ha happ ihf iha ihapp =>
    intro hs he
    exact ihapp (ihf (hs.app_inv hn).1 (he.mono fun _ => .appF hn))
      (iha (hs.app_inv hn).2 (he.mono fun _ => .appA hn))
  | letE hn hv hb ihv ihb =>
    intro hs he
    exact ihb (hs.let_inv hn).2.2 (.push (he.mono fun _ => .letB hn)
      (ihv (hs.let_inv hn).2.1 (he.mono fun _ => .letV hn)))
  | proj hn hs hp ihs ihp => intro hu he; exact ihp (ihs (hu.proj_inv hn) (he.mono fun _ => .proj hn))
  | beta hb ihb => intro hf ha; exact ihb hf.lam_syntax.2 (.push (hf.lam_env.mono fun _ => Or.inr) ha)
  | succLit => intro _ _; exact .nat
  | neutralApp => intro hf ha; exact hf.snoc (e := .app _) fun _ he => by cases he; exact ha
  | elimsNil => intro hf _; exact hf
  | elimsApp ha hs iha ihs => intro hf he; exact ihs (iha hf he.head) he.tail
  | elimsProjRed hc hw hp hs ihw ihp ihs => intro hf he; exact ihs (ihp (ihw hf)) he.tail
  | elimsProj stuck hp hs ihp ihs => intro hf he; exact ihs (ihp hf) he.tail
  | ctorProj hd hk hn hv => intro hs; exact hs.neutral_inv.2 _ (List.mem_of_getElem? hv)
  | neutralProj => intro hs; exact hs.snoc (e := .proj _ _) fun _ h => by cases h
  | strProj hc hw hp ihc ihw ihp => intro _; exact ihp (ihw ihc)
  | strNil hch hni hco hcn hol hchC hniC happ ht ihapp iht =>
    exact ihapp (.named hniC (by simp [Lvl.Constant, Lvl.zero])) (.named hchC (by simp))
  | strCons hL hch hco hcn hchC hcoC hcnC h1 h2 h3 h4 ht ihL ih1 ih2 ih3 ih4 iht =>
    exact ih4 (ih3 (ih1 (.named hcoC (by simp [Lvl.Constant, Lvl.zero])) (.named hchC (by simp)))
      (ih2 (.named hcnC (by simp)) .nat)) ihL
  | strCtor hn hL hol holC happ ihL ihapp => exact ihapp (.named holC (by simp)) ihL
  | stringIO hn ht => exact .named ht (by simp)
  | stringFull hn ht hs hL hol holC happ hv hc hc' ht' ihL ihapp ihv ihc ihc' => exact .named ht (by simp)
  | whnfRefl => intro hv; exact hv
  | whnfStep hs hw ihs ihw => intro hv; exact ihw (ihs hv)
  | stepLocal => intro hv; cases hv
  | stepNative h0 h1 h2 h3 h4 h5 ih3 ih4 => intro _; exact .native h5
  | stepDelta h0 h1 h2 h3 h4 h5 ih4 ih5 =>
    intro hv
    have levels := hv.constant_levels
    exact ih5 (ih4 ⟨(support.definitions _ _ _ _ h0 h1 h2).1,
      (support.definitions _ _ _ _ h0 h1 h2).under_root _ h3 levels⟩ .root) hv.neutral_inv.2
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 =>
    intro hv
    have levels := hv.constant_levels
    obtain ⟨hlead, hrest⟩ := hv.neutral_inv.2.leading
    have hm0 := hlead _ (List.mem_of_getElem? h3)
    have hc := ih7 (ih6 (ih5 (ih4 hm0)))
    have hcargs := ElimsUniverse.appArgs h8 hc.neutral_inv.2
    have supported := support.rules _ _ _ _ _ _ _ _ _ _ h0 h1 (List.mem_of_find?_eq_some h9)
    have hrhs := ih15 ⟨supported.1, supported.under_root _ h2 levels⟩ .root
    refine ih17 (ih16 hrhs (.appElims fun a ha => ?_)) hrest
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact hlead a (List.mem_of_mem_take ha)
    · exact hcargs a (List.mem_of_mem_drop ha)
    · exact hlead a (List.mem_of_mem_drop ha)
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih6 ih7 ih8 =>
    intro hv
    obtain ⟨hlead, hrest⟩ := hv.neutral_inv.2.leading
    have hq := ih3 (hlead _ (List.mem_of_getElem? h2))
    exact ih8 (ih7 (ih6 (hlead _ (List.mem_of_getElem? h5))
      (hq.neutral_inv.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (.appElims fun a ha => hlead a (List.mem_of_mem_drop ha))) hrest
  | iotaPlain => intro hm; exact hm
  | iotaKLike h0 ih0 => intro hm; exact ih0 hm
  | etaSame => intro hm; exact hm
  | etaExpand h0 h1 ih1 => intro hm; exact ih1 hm
  | litSame => intro hm; exact hm
  | litNat h0 => intro _; exact .natCtor h0
  | litStr h0 h1 ih0 ih1 => intro _; exact ih1 ih0
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h11' ih0 ih1 ih9 ih10 ih11 ih11' =>
    intro hm
    have ht := (TypeUniverse.whnf h1 ih1 (ih0 (.value hm))).neutral_inv
    have levels := ht.constant_levels
    exact ih9 (.named h8 levels) (.appElims fun a ha =>
      ElimsUniverse.appArgs h3 ht.neutral_inv.2 a (List.mem_of_mem_take ha))
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih2 ih3 ih5 ih13 ih14 =>
    intro hm
    have ht := (TypeUniverse.whnf h3 ih3 (ih2 (.value hm))).neutral_inv
    have levels := ht.constant_levels
    exact ih14 hm (ih13 (.named h12 levels) (.appElims fun a ha =>
      ElimsUniverse.appArgs h4 ht.neutral_inv.2 a (List.mem_of_mem_take ha)))
  | etaFieldsDone => intro _ hacc; exact hacc
  | etaFieldsNext h0 h1 h2 h3 ih1 ih2 ih3 => intro hm hacc; exact ih3 hm (ih2 hacc (ih1 hm))
  | instNil => intro hT _; exact hT
  | instCons h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro hT hargs
    exact ih3 (ih2 (TypeUniverse.whnf h0 ih0 hT) (hargs _ List.mem_cons_self))
      fun b hb => hargs b (List.mem_cons_of_mem _ hb)
  | majorPremise h0 h1 h2 h3 h4 ih0 ih1 ih2 ih4 =>
    intro hu hpre
    exact ih4 (TypeUniverse.whnf h2 ih2 (ih1 (.value (ih0 hu)) hpre))
  | domLam h0 ih0 => intro hl; exact ih0 hl.lam_inv.lam_syntax.1 (hl.lam_inv.lam_env.mono fun _ => Or.inl)
  | domPi h0 ih0 => intro hl; exact ih0 hl.pi_inv.pi_syntax.1 (hl.pi_inv.pi_env.mono fun _ => Or.inl)
  | domLamType => intro hl; cases hl with
    | value hv => cases hv
    | lamType hd _ _ => exact hd
  | constType h0 h1 h2 ih2 =>
    intro hu
    exact ih2 ⟨(support.types _ _ h0).1, (support.types _ _ h0).under_root _ h1 hu⟩ .root
  | headRigid => intro hh; cases hh with | rigid ht _ => exact .value ht
  | headLoc => intro hh; cases hh
  | headConst h0 h1 h2 h3 ih3 =>
    intro hh
    have levels := hh.constant_levels
    exact .value (ih3 levels)
  | inferBound h0 h1 h2 ih2 => intro _ he; exact ih2 (.value (he _ _ (.bound h0) h1))
  | inferFree h0 h1 h2 ih2 => intro hs _; exact (Nat.not_lt_zero _ (hs.1 _ (.here h0))).elim
  | inferSort h0 h1 h2 h3 => intro hs _; subst h3; exact .value (.sort (hs.2.sort_inv h0 h1).succ)
  | inferConst h0 h1 h2 ih2 =>
    intro hs _
    apply ih2
    exact .constant (fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact hs.2.const_inv h0 h1 v hv) (by simp)
  | inferNat h0 h1 h2 => intro _ _; exact .value (.named h2 (by simp))
  | inferStr h0 h1 ih1 => intro _ _; exact .value ih1
  | appIOUses h0 h1 h2 h3 h4 h5 h6 ih1 ih2 ih5 ih6 =>
    intro hs he
    exact ih6 (TypeUniverse.whnf h2 ih2 (ih1 (hs.app_inv h0).1 (he.mono fun _ => .appF h0)))
      (ih5 (hs.app_inv h0).2 (he.mono fun _ => .appA h0))
  | appIOAvoids h0 h1 h2 h3 h4 h5 ih1 ih2 ih5 =>
    intro hs he
    exact ih5 (TypeUniverse.whnf h2 ih2 (ih1 (hs.app_inv h0).1 (he.mono fun _ => .appF h0))) .unused
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h6b h7 h8 h9 ih1 ih2 ih4 ih5 ih6 ih6b ih8 ih9 =>
    intro hs he
    exact ih9 (TypeUniverse.whnf h2 ih2 (ih1 (hs.app_inv h0).1 (he.mono fun _ => .appF h0)))
      (ih8 (hs.app_inv h0).2 (he.mono fun _ => .appA h0))
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h6b h7 h8 ih1 ih2 ih4 ih5 ih6 ih6b ih8 =>
    intro hs he
    exact ih8 (TypeUniverse.whnf h2 ih2 (ih1 (hs.app_inv h0).1 (he.mono fun _ => .appF h0))) .unused
  | lamIO h0 h1 h2 ih1 =>
    intro hs he
    exact RuntimeUniverse.lamType_of h0 h2 hs he (ih1 (hs.lam_inv h0).1 (he.mono fun _ => .lamD h0))
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 =>
    intro hs he
    exact RuntimeUniverse.lamType_of h0 h7 hs he (ih3 (hs.lam_inv h0).1 (he.mono fun _ => .lamD h0))
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 ih7 =>
    intro hs he
    have hd := ih3 (hs.pi_inv h0).1 (he.mono fun _ => .piD h0)
    have hu := (TypeUniverse.whnf h2 ih2 (ih1 (hs.pi_inv h0).1 (he.mono fun _ => .piD h0))).sort_inv
    have hv := (TypeUniverse.whnf h7 ih7 (ih6 (hs.pi_inv h0).2
      (.push (he.mono fun _ => .piB h0) hd.rigidVar))).sort_inv
    exact .value (.sort (hu.imax hv))
  | letIO h0 h1 h2 ih1 ih2 =>
    intro hs he
    exact ih2 (hs.let_inv h0).2.2 (.push (he.mono fun _ => .letB h0)
      (ih1 (hs.let_inv h0).2.1 (he.mono fun _ => .letV h0)))
  | letFull h0 h1 h2 h3 h4 h5 h5b h6 h7 ih1 ih2 ih3 ih4 ih5 ih5b ih6 ih7 =>
    intro hs he
    exact ih7 (hs.let_inv h0).2.2 (.push (he.mono fun _ => .letB h0)
      (ih6 (hs.let_inv h0).2.1 (he.mono fun _ => .letV h0)))
  | inferProj h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro hs he
    exact .value (ih3 (ih2 (hs.proj_inv h0) (he.mono fun _ => .proj h0))
      (ih1 (hs.proj_inv h0) (he.mono fun _ => .proj h0)))
  | ioOfFull h0 ih0 => intro hs he; exact ih0 hs he
  | vSortIO => intro h; exact .value (.sort h.sort_inv.succ)
  | vSortFull h0 => intro h; exact .value (.sort h.sort_inv.succ)
  | vNat h0 h1 => intro _; exact .value (.named h1 (by simp))
  | vStr h0 ih0 => intro _; exact .value ih0
  | vLamIO h0 ih0 => intro hl; exact RuntimeUniverse.lamType_of_lam hl.lam_inv (ih0 hl)
  | vLamFull h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 ih5 => intro hl; exact RuntimeUniverse.lamType_of_lam hl.lam_inv (ih2 hl)
  | vPiIO h0 h1 ih1 => intro hp; exact .value (.sort (ih1 hp))
  | vPiFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih2 ih5 ih6 =>
    intro hp
    have hd := ih2 hp
    have hu := (TypeUniverse.whnf h1 ih1 (ih0 hp.pi_inv.pi_syntax.1
      (hp.pi_inv.pi_env.mono fun _ => Or.inl))).sort_inv
    have hv := (TypeUniverse.whnf h6 ih6 (ih5 hp.pi_inv.pi_syntax.2
      (.push (hp.pi_inv.pi_env.mono fun _ => Or.inr) hd.rigidVar))).sort_inv
    exact .value (.sort (hu.imax hv))
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih4 ih5 ih6 =>
    intro hp
    cases hp with
    | value hv => cases hv
    | lamType hd hb he =>
      have hu := (TypeUniverse.whnf h1 ih1 (ih0 (.value hd))).sort_inv
      have hv := (TypeUniverse.whnf h6 ih6 (ih5 (ih4 (.lamType hd hb he) hd.rigidVar))).sort_inv
      exact .value (.sort (hu.imax hv))
  | vNeutral h0 h1 ih0 ih1 =>
    intro hv
    obtain ⟨hh, hes⟩ := hv.neutral_inv.neutral_inv
    exact ih1 hh (ih0 hh) hes
  | vtypeVariant related typed ih => intro hv; exact ih (hv.tagVariant related)
  | spineNil => intro _ hT _; exact hT
  | spineAppIO h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro hc hT hes
    exact ih3 (hc.snoc fun a he => by cases he; exact hes.head)
      (ih2 (TypeUniverse.whnf h0 ih0 hT) hes.head) hes.tail
  | spineAppFull h0 h1 h2 h3 h4 h4b h5 h6 ih0 ih2 ih3 ih4 ih4b ih5 ih6 =>
    intro hc hT hes
    exact ih6 (hc.snoc fun a he => by cases he; exact hes.head)
      (ih5 (TypeUniverse.whnf h0 ih0 hT) hes.head) hes.tail
  | spineProj h0 h1 ih0 ih1 =>
    intro hc hT hes
    exact ih1 (hc.snoc fun a he => by cases he) (.value (ih0 hc hT)) hes.tail
  | instPi h0 ih0 =>
    intro hp ha
    exact .value (ih0 hp.pi_inv.pi_syntax.2 (.push (hp.pi_inv.pi_env.mono fun _ => Or.inr) ha))
  | instLamType h0 ih0 =>
    intro hp ha
    cases hp with
    | value hv => cases hv
    | lamType hd hb he => exact ih0 hb (.push he ha)
  | levelSort h0 ih0 => intro hT; exact (TypeUniverse.whnf h0 ih0 hT).sort_inv.succ
  | levelPi h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih6 ih7 =>
    intro hT
    have hp := TypeUniverse.whnf h0 ih0 hT
    have hd := ih2 hp
    exact (ih3 (.value hd)).imax (ih7 (ih6 hp hd.rigidVar))
  | levelNeutral h0 h1 h2 ih0 ih1 ih2 =>
    intro hT
    exact (TypeUniverse.whnf h2 ih2 (ih1 (TypeUniverse.whnf h0 ih0 hT))).sort_inv
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 =>
    intro hs hst
    have ht := (TypeUniverse.whnf h0 ih0 hst).neutral_inv
    have levels := ht.constant_levels
    have hargs := ElimsUniverse.appArgs h1 ht.neutral_inv.2
    exact ih12 (TypeUniverse.whnf h10 ih10 (ih9 hs (ih8 (.value (ih7 levels))
      fun a ha => hargs a (List.mem_of_mem_take ha))))
  | projFieldsDone => intro _ hT; exact hT
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih4 ih5 ih6 ih7 ih8 =>
    intro hs hT
    exact ih8 hs (ih7 (TypeUniverse.whnf h1 ih1 hT) (ih6 hs))
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 ih1 ih4 ih5 =>
    intro hs hT
    exact ih5 hs (ih4 (TypeUniverse.whnf h1 ih1 hT) .unused)
  | _ => trivial

/-- Actual string expansions and their supplied weak-head reductions retain universe support. -/
theorem stringExposureUniverse_of_declarationSupport {W} (support : DeclarationUniverseSupport W) :
    StringExposureUniverse W := by
  intro Δ e c c' n i r expansion reduced _projected
  exact (reduced.universe_support support (expansion.universe_support support)).universeVal

/-- Every represented evaluator world supplies the declaration syntax support needed by monomorphic scope replay. -/
theorem scopeIndependentInfer_of_declarationUniversesBT (W : World)
    (names : verified_arena.Arena env.NameKey) : ScopeIndependentInferBT W names := by
  apply scopeIndependentInfer_of_representedStringExposureBT
  rintro ⟨G, Δ, engine, inv⟩
  exact stringExposureUniverse_of_declarationSupport inv.world.declarationUniverses

end Kernel.Proof.Nbe
