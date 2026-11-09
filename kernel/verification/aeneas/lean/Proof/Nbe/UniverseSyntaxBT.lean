import Proof.Nbe.UniverseScopeBT
import Proof.Nbe.UniverseInstanceScope
import Proof.Nbe.NeedsBT
import Proof.Nbe.TermMetadataBE
import Proof.Nbe.ImportLevelPrimitiveBE
import Proof.Nbe.SameClosureBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A universe level whose value is independent of its assignment. -/
def Lvl.Constant (u : Lvl) : Prop := ∀ φ ψ, u φ = u ψ

theorem Lvl.Constant.under {u : Lvl} (hu : u.Constant) (σ : CEnv) : (u.under σ).Constant :=
  fun φ ψ => hu (σ.subst φ) (σ.subst ψ)

theorem Lvl.Constant.allows {u : Lvl} (hu : u.Constant) (Δ : Ctx) : Δ.Allows u :=
  fun φ ψ _ => hu φ ψ

/-- Parameter-free syntax, with universe leaves read in the evaluator world. -/
inductive UniverseClosed (W : World) : U32 → Prop
  | bound {e i} : W.node e = some (.Bound i) → UniverseClosed W e
  | free {e i} : W.node e = some (.Free i) → UniverseClosed W e
  | sort {e j u} : W.node e = some (.Sort j) → W.level j = some u → u.Constant → UniverseClosed W e
  | const {e n us ls} : W.node e = some (.Const n us) → W.args us = some ls →
      (∀ u ∈ ls, u.Constant) → UniverseClosed W e
  | nat {e b} : W.node e = some (.Nat b) → UniverseClosed W e
  | str {e s} : W.node e = some (.Str s) → UniverseClosed W e
  | app {e f a} : W.node e = some (.App f a) → UniverseClosed W f → UniverseClosed W a → UniverseClosed W e
  | lam {e d b} : W.node e = some (.Lam d b) → UniverseClosed W d → UniverseClosed W b → UniverseClosed W e
  | pi {e d b} : W.node e = some (.Pi d b) → UniverseClosed W d → UniverseClosed W b → UniverseClosed W e
  | letE {e t v b} : W.node e = some (.Let t v b) → UniverseClosed W t → UniverseClosed W v →
      UniverseClosed W b → UniverseClosed W e
  | proj {e n i s} : W.node e = some (.Proj n i s) → UniverseClosed W s → UniverseClosed W e

namespace UniverseClosed

theorem sort_inv {W e j u} (h : UniverseClosed W e) (hn : W.node e = some (.Sort j))
    (hl : W.level j = some u) : u.Constant := by cases h <;> simp_all

theorem const_inv {W e n us ls} (h : UniverseClosed W e) (hn : W.node e = some (.Const n us))
    (hl : W.args us = some ls) : ∀ u ∈ ls, u.Constant := by cases h <;> simp_all

theorem app_inv {W e f a} (h : UniverseClosed W e) (hn : W.node e = some (.App f a)) :
    UniverseClosed W f ∧ UniverseClosed W a := by cases h <;> simp_all

theorem lam_inv {W e d b} (h : UniverseClosed W e) (hn : W.node e = some (.Lam d b)) :
    UniverseClosed W d ∧ UniverseClosed W b := by cases h <;> simp_all

theorem pi_inv {W e d b} (h : UniverseClosed W e) (hn : W.node e = some (.Pi d b)) :
    UniverseClosed W d ∧ UniverseClosed W b := by cases h <;> simp_all

theorem let_inv {W e t v b} (h : UniverseClosed W e) (hn : W.node e = some (.Let t v b)) :
    UniverseClosed W t ∧ UniverseClosed W v ∧ UniverseClosed W b := by cases h <;> simp_all

theorem proj_inv {W e n i s} (h : UniverseClosed W e) (hn : W.node e = some (.Proj n i s)) :
    UniverseClosed W s := by cases h <;> simp_all

end UniverseClosed

/-- Every universe leaf is constant after the environment's captured substitution. -/
def UniverseUnder (W : World) (σ : CEnv) (e : U32) : Prop :=
  ∀ level, UniverseLeaf W e level → (level.under σ).Constant

namespace UniverseUnder

theorem sub {W σ e c} (h : UniverseUnder W σ e)
    (leaves : ∀ level, UniverseLeaf W c level → UniverseLeaf W e level) :
    UniverseUnder W σ c := fun level leaf => h level (leaves level leaf)

theorem push {W σ e a} (h : UniverseUnder W σ e) : UniverseUnder W (σ.push a) e := h

theorem agree {W σ σ' e} (h : UniverseUnder W σ e) (same : σ.subst = σ'.subst) :
    UniverseUnder W σ' e := by
  intro level leaf left right
  change level (σ'.subst left) = level (σ'.subst right)
  rw [← same]
  exact h level leaf left right

theorem sort_inv {W σ e j u} (h : UniverseUnder W σ e) (hn : W.node e = some (.Sort j))
    (hl : W.level j = some u) : (u.under σ).Constant := h u (.sort hn hl)

theorem const_inv {W σ e n us ls} (h : UniverseUnder W σ e) (hn : W.node e = some (.Const n us))
    (hl : W.args us = some ls) : ∀ u ∈ ls, (u.under σ).Constant :=
  fun u member => h u (.constant hn hl member)

theorem app_inv {W σ e f a} (h : UniverseUnder W σ e) (hn : W.node e = some (.App f a)) :
    UniverseUnder W σ f ∧ UniverseUnder W σ a :=
  ⟨h.sub (fun _ => .appFunction hn), h.sub (fun _ => .appArgument hn)⟩

theorem lam_inv {W σ e d b} (h : UniverseUnder W σ e) (hn : W.node e = some (.Lam d b)) :
    UniverseUnder W σ d ∧ UniverseUnder W σ b :=
  ⟨h.sub (fun _ => .lamDomain hn), h.sub (fun _ => .lamBody hn)⟩

theorem pi_inv {W σ e d b} (h : UniverseUnder W σ e) (hn : W.node e = some (.Pi d b)) :
    UniverseUnder W σ d ∧ UniverseUnder W σ b :=
  ⟨h.sub (fun _ => .piDomain hn), h.sub (fun _ => .piBody hn)⟩

theorem let_inv {W σ e t v b} (h : UniverseUnder W σ e) (hn : W.node e = some (.Let t v b)) :
    UniverseUnder W σ t ∧ UniverseUnder W σ v ∧ UniverseUnder W σ b :=
  ⟨h.sub (fun _ => .letType hn), h.sub (fun _ => .letValue hn), h.sub (fun _ => .letBody hn)⟩

theorem proj_inv {W σ e n i s} (h : UniverseUnder W σ e) (hn : W.node e = some (.Proj n i s)) :
    UniverseUnder W σ s := h.sub (fun _ => .projection hn)

end UniverseUnder

/-- Raw parameter-free syntax remains constant under every captured substitution. -/
theorem UniverseClosed.under {W e} (h : UniverseClosed W e) (σ : CEnv) : UniverseUnder W σ e := by
  intro level leaf
  induction leaf <;> cases h <;> simp_all [Lvl.Constant.under]

/-- The universe checks consulted by a neutral head. Rigid and local heads
return their recorded types without checking those types' universe support. -/
def HeadUniverseClosed : CHead → Prop
  | .const _ us _ => ∀ u ∈ us, u.Constant
  | _ => True

/-- Values with constant instantiated universe leaves. Closure syntax is checked under its captured substitution, and captures only at observed indices. -/
inductive UniverseVal (W : World) : CVal → Prop
  | neutral {h es} : HeadUniverseClosed h →
      (∀ a, CElim.app a ∈ es → UniverseVal W a) → UniverseVal W (.neutral h es)
  | lam {d σ b} : UniverseUnder W σ d → UniverseUnder W σ b →
      (∀ i a, (Mentions W d i ∨ Mentions W b (i + 1)) → σ.cell i = some a → UniverseVal W a) →
      UniverseVal W (.lam d σ b)
  | pi {d σ b} : UniverseUnder W σ d → UniverseUnder W σ b →
      (∀ i a, (Mentions W d i ∨ Mentions W b (i + 1)) → σ.cell i = some a → UniverseVal W a) →
      UniverseVal W (.pi d σ b)
  | sort {u} : u.Constant → UniverseVal W (.sort u)
  | nat {n} : UniverseVal W (.nat n)
  | str {e} : UniverseVal W (.str e)
  | unused : UniverseVal W .unused

/-- Universe support under an environment depends only on its substitution. -/
theorem UniverseUnder.of_subst {W σ σ' e} (h : UniverseUnder W σ e) (hs : σ.subst = σ'.subst) :
    UniverseUnder W σ' e := fun level hl => by
  have he : level.under σ' = level.under σ := by funext φ; simp only [Lvl.under, hs]
  rw [he]
  exact h level hl

/-- Tag variants keep the universe-support invariant: they keep the shape,
the constants' levels and the observed captures, up to variation. -/
theorem UniverseVal.tagVariant {W c c'} (h : UniverseVal W c) (hv : TagVariant W.ClassFits c c') :
    UniverseVal W c' := by
  induction h generalizing c' with
  | neutral hh _ ihes =>
    obtain ⟨h', _, rfl, hh', hs⟩ := hv.neutral_inv
    refine .neutral ?_ fun a' ha' => ?_
    · cases hh' <;> exact hh
    · obtain ⟨a, ha, hva⟩ := CElim.TagVariants.app_rev hs a' ha'
      exact ihes a ha hva
  | lam hd hb _ ihc =>
    cases hv with
    | lam hσ =>
      have hs := CEnv.TagVariant.subst_eq hσ
      refine .lam (hd.of_subst hs) (hb.of_subst hs) fun i a' hi ha' => ?_
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      exact ihc i a hi ha hva
  | pi hd hb _ ihc =>
    cases hv with
    | pi hσ =>
      have hs := CEnv.TagVariant.subst_eq hσ
      refine .pi (hd.of_subst hs) (hb.of_subst hs) fun i a' hi ha' => ?_
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      exact ihc i a hi ha hva
  | sort hu => rw [hv.sort_inv]; exact .sort hu
  | nat => rw [hv.nat_inv]; exact .nat
  | str => rw [hv.str_inv]; exact .str
  | unused => cases hv; exact .unused

/-- All observed captured values satisfy the universe-support invariant. -/
def UniverseCaptures (W : World) (σ : CEnv) (e : U32) : Prop :=
  ∀ i a, Mentions W e i → σ.cell i = some a → UniverseVal W a

namespace UniverseCaptures

theorem sub {W σ e c} (h : UniverseCaptures W σ e)
    (hm : ∀ i, Mentions W c i → Mentions W e i) : UniverseCaptures W σ c :=
  fun i a hi ha => h i a (hm i hi) ha

theorem under {W σ e c a} (h : UniverseCaptures W σ e)
    (hm : ∀ i, Mentions W c (i + 1) → Mentions W e i) (ha : UniverseVal W a) :
    UniverseCaptures W (σ.push a) c := by
  intro i v hi hv
  cases i with
  | zero => cases hv; exact ha
  | succ i => exact h i v (hm i hi) hv

theorem agree {W σ σ' e} (h : UniverseCaptures W σ e) (he : Agree W e σ σ') :
    UniverseCaptures W σ' e := fun i a hi ha => h i a hi ((he.2 i hi).trans ha)

end UniverseCaptures

namespace UniverseVal

theorem named {W n us a} (h : World.Named W n us a) (hu : ∀ u ∈ us, u.Constant) : UniverseVal W a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact .neutral hu (by simp)

theorem rigid {W k D} : UniverseVal W (.rigidVar k D) := .neutral trivial (by simp)

theorem snoc {W h es ce} (hval : UniverseVal W (.neutral h es))
    (ha : ∀ a, ce = .app a → UniverseVal W a) : UniverseVal W (.neutral h (es ++ [ce])) := by
  cases hval with
  | neutral hh hes =>
    refine .neutral hh (fun a hm => ?_)
    rcases List.mem_append.mp hm with hm | hm
    · exact hes a hm
    · exact ha a (List.mem_singleton.mp hm).symm

end UniverseVal

/-- A string constructor representation whose weak head cannot reduce. -/
def UniverseInert : CVal → Prop
  | .neutral (.const _ _ c) _ => c = .Constructor ∨ c = .Opaque
  | .nat _ => True
  | _ => False

theorem UniverseInert.whnf {W Δ v r} (hv : UniverseInert v) (h : WhnfD W Δ v r) : r = v := by
  cases h with
  | whnfRefl => rfl
  | whnfStep hs hw =>
    cases v <;> try contradiction
    case neutral h es =>
      cases h <;> try contradiction
      case const n us c =>
        rcases hv with rfl | rfl <;> cases hs <;> simp_all

/-- Universe support of an actual string expansion after the reduction used by a projection. The recorded class is supplied by the expansion, without a global class requirement on the known name. -/
def StringExposureUniverse (W : World) : Prop :=
  ∀ Δ e c c' n i r, Derives W Δ (.strCtor (.str e) c) → WhnfD W Δ c c' →
    Derives W Δ (.project c' n i r) → UniverseVal W c'

private def ScopeClaim (W : World) (Δ : Ctx) : Form → Prop
  | .eval σ e v => UniverseUnder W σ e → UniverseCaptures W σ e → UniverseVal W v
  | .apply f a r => UniverseVal W f → UniverseVal W a → UniverseVal W r
  | .project s _ _ r => UniverseVal W s → UniverseVal W r
  | .strList check cs r => UniverseVal W r ∧ ∀ ps sc, Derives W (Δ.rescope ps sc) (.strList check cs r)
  | .strCtor _ r => UniverseVal W r
  | .infer g σ e T => UniverseUnder W σ e → UniverseCaptures W σ e →
      ∀ ps sc, InferD W (Δ.rescope ps sc) g σ e T
  | .vtype g a T => UniverseVal W a → ∀ ps sc, VTypeD W (Δ.rescope ps sc) g a T
  | .headTy g h T => HeadUniverseClosed h → ∀ ps sc, Derives W (Δ.rescope ps sc) (.headTy g h T)
  | .spine g c T es U => (∀ a, CElim.app a ∈ es → UniverseVal W a) →
      ∀ ps sc, Derives W (Δ.rescope ps sc) (.spine g c T es U)
  | .stringType g a T => ∀ ps sc, Derives W (Δ.rescope ps sc) (.stringType g a T)
  | _ => True

private theorem scopeClaim {W Δ f} (exposure : StringExposureUniverse W) (h : Derives W Δ f) :
    ScopeClaim W Δ f := by
  induction h
  all_goals dsimp only [ScopeClaim] at *
  case bound hn hv => exact fun _ hc => hc _ _ (.bound hn) hv
  case free hn hl => exact fun _ _ => .neutral trivial (by simp)
  case sort hn hl hv =>
    intro hm _
    subst_vars
    exact .sort (hm.sort_inv hn hl)
  case const hn hl hc hv =>
    intro hm _
    subst_vars
    exact .neutral (by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact hm.const_inv hn hl v hv) (by simp)
  case nat => exact fun _ _ => .nat
  case str => exact fun _ _ => .str
  case lam hn ha =>
    intro hm hc
    obtain ⟨hd, hb⟩ := hm.lam_inv hn
    have hc := hc.agree ha
    exact .lam (hd.agree ha.1) (hb.agree ha.1) (fun i a hi hv => hc i a (hi.elim (Mentions.lamD hn) (Mentions.lamB hn)) hv)
  case pi hn ha =>
    intro hm hc
    obtain ⟨hd, hb⟩ := hm.pi_inv hn
    have hc := hc.agree ha
    exact .pi (hd.agree ha.1) (hb.agree ha.1) (fun i a hi hv => hc i a (hi.elim (Mentions.piD hn) (Mentions.piB hn)) hv)
  case app hn _ _ _ ihf iha ihapp =>
    intro hm hc
    obtain ⟨hf, ha⟩ := hm.app_inv hn
    exact ihapp (ihf hf (hc.sub fun _ h => .appF hn h)) (iha ha (hc.sub fun _ h => .appA hn h))
  case letE hn _ _ ihv ihb =>
    intro hm hc
    obtain ⟨ht, hv, hb⟩ := hm.let_inv hn
    exact ihb hb (hc.under (fun _ h => .letB hn h) (ihv hv (hc.sub fun _ h => .letV hn h)))
  case proj hn _ _ ihs ihp =>
    intro hm hc
    exact ihp (ihs (hm.proj_inv hn) (hc.sub fun _ h => .proj hn h))
  case beta he ih =>
    intro hf ha
    cases hf with
    | lam hd hb hc =>
      apply ih hb
      intro i v hi hv
      cases i with
      | zero => cases hv; exact ha
      | succ i => exact hc i v (.inr hi) hv
  case succLit => exact fun _ _ => .nat
  case neutralApp hn => exact fun hf ha => hf.snoc (fun _ he => by cases he; exact ha)
  case ctorProj hd hk hn hv =>
    intro hs
    cases hs with
    | neutral hh he => exact he _ (List.mem_of_getElem? hv)
  case neutralProj hp => exact fun hs => hs.snoc (by intro a h; cases h)
  case strProj hc hw hp ihc ihw ihp =>
    intro _
    exact ihp (exposure _ _ _ _ _ _ _ hc hw hp)
  case strNil hch hni hco hcn hol hchC hniC happ ht ihapp iht =>
    have hs := ihapp (UniverseVal.named hniC (by simp [Lvl.Constant, Lvl.zero]))
      (UniverseVal.named hchC (by simp))
    exact ⟨hs, fun ps sc => .strNil hch hni hco hcn hol hchC hniC
      (happ.unscoped trivial (fun _ _ h => h)) (fun hc => iht hc hs ps sc)⟩
  case strCons hL hch hco hcn hchC hcoC hcnC h1 h2 h3 h4 ht ihL ih1 ih2 ih3 ih4 iht =>
    have sch := UniverseVal.named hchC (by simp)
    have sco := UniverseVal.named hcoC (by simp [Lvl.Constant, Lvl.zero])
    have scn := UniverseVal.named hcnC (by simp)
    have s1 := ih1 sco sch
    have s2 := ih2 scn .nat
    have s3 := ih3 s1 s2
    have sr := ih4 s3 ihL.1
    exact ⟨sr, fun ps sc => .strCons (ihL.2 ps sc) hch hco hcn hchC hcoC hcnC
      (h1.unscoped trivial (fun _ _ h => h)) (h2.unscoped trivial (fun _ _ h => h))
      (h3.unscoped trivial (fun _ _ h => h)) (h4.unscoped trivial (fun _ _ h => h))
      (fun hc => iht hc sr ps sc)⟩
  case strCtor hn hL hol holC happ ihL ihapp =>
    exact ihapp (UniverseVal.named holC (by simp)) ihL.1
  case stringIO hn ht => exact fun _ _ => .stringIO hn ht
  case stringFull hn ht hs hL hol holC happ hv hc ht' ihL ihapp ihv ihc =>
    have sC := ihapp (UniverseVal.named holC (by simp)) ihL.1
    exact fun ps sc => .stringFull hn ht hs (ihL.2 ps sc) hol holC
      (happ.unscoped trivial (fun _ _ h => h)) (ihv sC ps sc)
      (hc.unscoped trivial (fun _ _ h => h)) ht'
  case headRigid => exact fun _ _ _ => .headRigid
  case headLoc => exact fun _ _ _ => .headLoc
  case headConst hd hl hs ht iht =>
    intro hu ps sc
    exact .headConst hd hl (fun hg => ⟨(hs hg).1, fun u hm => (hu u hm).allows _⟩)
      (ht.unscoped trivial (fun _ _ h => h))
  case inferBound hn hv ht iht =>
    intro hm hc ps sc
    exact .inferBound hn hv (iht (hc _ _ (.bound hn) hv) ps sc)
  case inferFree hn hl ht iht =>
    exact fun _ _ ps sc => .inferFree hn hl (ht.unscoped rfl (fun _ _ h => h))
  case inferSort hn hl ha he =>
    intro hm hc ps sc
    exact .inferSort hn hl (fun _ => (hm.sort_inv hn hl).allows _) he
  case inferConst hn hl ht iht =>
    intro hm hc ps sc
    apply Derives.inferConst hn hl (iht ?_ ps sc)
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact hm.const_inv hn hl v hv
  case inferNat hn hk ht => exact fun _ _ _ _ => .inferNat hn hk ht
  case inferStr hn ht iht => exact fun _ _ ps sc => .inferStr hn (iht ps sc)
  case appIOUses hn hf hw hp hu ha hi ihf ihw iha ihi =>
    intro hm hc ps sc
    obtain ⟨hmf, hma⟩ := hm.app_inv hn
    exact .appIOUses hn (ihf hmf (hc.sub fun _ h => .appF hn h) ps sc)
      (hw.unscoped trivial (fun _ _ h => h)) hp hu
      (ha.unscoped trivial (fun _ _ h => h)) (hi.unscoped trivial (fun _ _ h => h))
  case appIOAvoids hn hf hw hp hu hi ihf ihw ihi =>
    intro hm hc ps sc
    obtain ⟨hmf, hma⟩ := hm.app_inv hn
    exact .appIOAvoids hn (ihf hmf (hc.sub fun _ h => .appF hn h) ps sc)
      (hw.unscoped trivial (fun _ _ h => h)) hp hu (hi.unscoped trivial (fun _ _ h => h))
  case appFullUses hn hf hw hp hd ha hconv hconv' hu he hi ihf ihw ihd iha ihconv ihconv' ihe ihi =>
    intro hm hc ps sc
    obtain ⟨hmf, hma⟩ := hm.app_inv hn
    exact .appFullUses hn (ihf hmf (hc.sub fun _ h => .appF hn h) ps sc)
      (hw.unscoped trivial (fun _ _ h => h)) hp (hd.unscoped trivial (fun _ _ h => h))
      (iha hma (hc.sub fun _ h => .appA hn h) ps sc)
      (fun hd₁ => (hconv hd₁).unscoped trivial (fun _ _ h => h))
      (fun hd₁ => (hconv' hd₁).unscoped trivial (fun _ _ h => h)) hu
      (he.unscoped trivial (fun _ _ h => h)) (hi.unscoped trivial (fun _ _ h => h))
  case appFullAvoids hn hf hw hp hd ha hconv hconv' hu hi ihf ihw ihd iha ihconv ihconv' ihi =>
    intro hm hc ps sc
    obtain ⟨hmf, hma⟩ := hm.app_inv hn
    exact .appFullAvoids hn (ihf hmf (hc.sub fun _ h => .appF hn h) ps sc)
      (hw.unscoped trivial (fun _ _ h => h)) hp (hd.unscoped trivial (fun _ _ h => h))
      (iha hma (hc.sub fun _ h => .appA hn h) ps sc)
      (fun hd₁ => (hconv hd₁).unscoped trivial (fun _ _ h => h))
      (fun hd₁ => (hconv' hd₁).unscoped trivial (fun _ _ h => h)) hu (hi.unscoped trivial (fun _ _ h => h))
  case lamIO hn hd ha ihd =>
    exact fun _ _ ps sc => .lamIO hn (hd.unscoped trivial (fun _ _ h => h)) ha
  case lamFull hn hd hw he hfσ hfd hb ha ihd ihw ihe ihb =>
    intro hm hc ps sc
    obtain ⟨hmd, hmb⟩ := hm.lam_inv hn
    have sv := ihe hmd (hc.sub fun _ h => .lamD hn h)
    exact .lamFull hn (ihd hmd (hc.sub fun _ h => .lamD hn h) ps sc)
      (hw.unscoped trivial (fun _ _ h => h)) (he.unscoped trivial (fun _ _ h => h)) hfσ hfd
      (ihb hmb (hc.under (fun _ h => .lamB hn h) UniverseVal.rigid) ps sc) ha
  case inferPi hn hd hw he hfσ hfd hb hwb ihd ihw ihe ihb ihwb =>
    intro hm hc ps sc
    obtain ⟨hmd, hmb⟩ := hm.pi_inv hn
    exact .inferPi hn (ihd hmd (hc.sub fun _ h => .piD hn h) ps sc)
      (hw.unscoped trivial (fun _ _ h => h)) (he.unscoped trivial (fun _ _ h => h)) hfσ hfd
      (ihb hmb (hc.under (fun _ h => .piB hn h) UniverseVal.rigid) ps sc)
      (hwb.unscoped trivial (fun _ _ h => h))
  case letIO hn hv hb ihv ihb =>
    intro hm hc ps sc
    obtain ⟨hmt, hmv, hmb⟩ := hm.let_inv hn
    exact .letIO hn (hv.unscoped trivial (fun _ _ h => h))
      (ihb hmb (hc.under (fun _ h => .letB hn h) (ihv hmv (hc.sub fun _ h => .letV hn h))) ps sc)
  case letFull hn ht hw hv he hc hc' hx hb iht ihw ihv ihe ihc ihc' ihx ihb =>
    intro hm hcap ps sc
    obtain ⟨hmt, hmv, hmb⟩ := hm.let_inv hn
    exact .letFull hn (iht hmt (hcap.sub fun _ h => .letT hn h) ps sc)
      (hw.unscoped trivial (fun _ _ h => h)) (ihv hmv (hcap.sub fun _ h => .letV hn h) ps sc)
      (he.unscoped trivial (fun _ _ h => h)) (fun hd₁ => (hc hd₁).unscoped trivial (fun _ _ h => h))
      (fun hd₁ => (hc' hd₁).unscoped trivial (fun _ _ h => h)) (hx.unscoped trivial (fun _ _ h => h))
      (ihb hmb (hcap.under (fun _ h => .letB hn h) (ihx hmv (hcap.sub fun _ h => .letV hn h))) ps sc)
  case inferProj hn ht hv hp iht ihv ihp =>
    exact fun hm hc ps sc => .inferProj hn (iht (hm.proj_inv hn) (hc.sub fun _ h => .proj hn h) ps sc)
      (hv.unscoped trivial (fun _ _ h => h)) (hp.unscoped trivial (fun _ _ h => h))
  case ioOfFull ht iht => exact fun _ _ _ _ => .ioOfFull ht
  case vSortIO => exact fun _ _ _ => .vSortIO
  case vSortFull ha =>
    intro hv ps sc
    cases hv with
    | sort hu => exact .vSortFull (hu.allows _)
  case vNat hk ht => exact fun _ _ _ => .vNat hk ht
  case vStr ht iht => exact fun _ ps sc => .vStr (iht ps sc)
  case vLamIO hd ihd => exact fun _ _ _ => .vLamIO (hd.unscoped trivial (fun _ _ h => h))
  case vLamFull hd hw he hfσ hfd hb ihd ihw ihe ihb =>
    intro hv ps sc
    cases hv with
    | lam hmd hmb hcap =>
      exact .vLamFull (ihd hmd (fun i a hi ha => hcap i a (.inl hi) ha) ps sc)
        (hw.unscoped trivial (fun _ _ h => h)) (he.unscoped trivial (fun _ _ h => h)) hfσ hfd
        (ihb hmb (by
          intro i a hi ha
          cases i with
          | zero => cases ha; exact UniverseVal.rigid
          | succ i => exact hcap i a (.inr hi) ha) ps sc)
  case vPiIO hp hl ihl => exact fun _ _ _ => .vPiIO hp (hl.unscoped trivial (fun _ _ h => h))
  case vPiFull hd hw he hfσ hfd hb hwb ihd ihw ihe ihb ihwb =>
    intro hv ps sc
    cases hv with
    | pi hmd hmb hcap =>
      exact .vPiFull (ihd hmd (fun i a hi ha => hcap i a (.inl hi) ha) ps sc)
        (hw.unscoped trivial (fun _ _ h => h)) (he.unscoped trivial (fun _ _ h => h)) hfσ hfd
        (ihb hmb (by
          intro i a hi ha
          cases i with
          | zero => cases ha; exact UniverseVal.rigid
          | succ i => exact hcap i a (.inr hi) ha) ps sc)
        (hwb.unscoped trivial (fun _ _ h => h))
  case vLamTypeFull => intro hv; cases hv
  case vNeutral hh hs ihh ihs =>
    intro hv ps sc
    cases hv with
    | neutral hh' hes => exact .vNeutral (ihh hh' ps sc) (ihs hes ps sc)
  case vtypeVariant hv _ ih => exact fun hu ps sc => .vtypeVariant hv (ih (hu.tagVariant hv) ps sc)
  case spineNil => exact fun _ _ _ => .spineNil
  case spineAppIO hw hp hi hs ihw ihi ihs =>
    intro he ps sc
    exact .spineAppIO (hw.unscoped trivial (fun _ _ h => h)) hp (hi.unscoped trivial (fun _ _ h => h))
      (ihs (fun a ha => he a (List.mem_cons_of_mem _ ha)) ps sc)
  case spineAppFull hw hp hd ha hc hc' hi hs ihw ihd iha ihc ihc' ihi ihs =>
    intro he ps sc
    exact .spineAppFull (hw.unscoped trivial (fun _ _ h => h)) hp (hd.unscoped trivial (fun _ _ h => h))
      (iha (he _ (List.mem_cons_self ..)) ps sc) (fun hd₁ => (hc hd₁).unscoped trivial (fun _ _ h => h))
      (fun hd₁ => (hc' hd₁).unscoped trivial (fun _ _ h => h)) (hi.unscoped trivial (fun _ _ h => h)) (ihs (fun a ha => he a (List.mem_cons_of_mem _ ha)) ps sc)
  case spineProj hp hs ihp ihs =>
    exact fun he ps sc => .spineProj (hp.unscoped trivial (fun _ _ h => h))
      (ihs (fun a ha => he a (List.mem_cons_of_mem _ ha)) ps sc)

/-- Full inference replays at every scope when universe leaves under the captured substitution and all observed captures are constant. -/
theorem InferD.rescope_universeUnder {W Δ g σ e T} (hc : StringExposureUniverse W)
    (h : InferD W Δ g σ e T) (hm : UniverseUnder W σ e) (he : UniverseCaptures W σ e)
    (ps sc) : InferD W (Δ.rescope ps sc) g σ e T := scopeClaim hc h hm he ps sc

/-- Parameter-free level syntax denotes a constant universe level. -/
theorem level_constant_of_no_param {u : ConLeche.Level} (h : u.hasParam = false) :
    Lvl.Constant (fun φ => u.eval φ) := by
  induction u with
  | zero => exact fun _ _ => rfl
  | param => simp [ConLeche.Level.hasParam] at h
  | succ u ih => exact fun φ ψ => congrArg Nat.succ (ih h φ ψ)
  | max u v ihu ihv =>
    obtain ⟨hu, hv⟩ := Bool.or_eq_false_iff.mp h
    exact fun φ ψ => congrArg₂ Nat.max (ihu hu φ ψ) (ihv hv φ ψ)
  | imax u v ihu ihv =>
    obtain ⟨hu, hv⟩ := Bool.or_eq_false_iff.mp h
    intro φ ψ
    simp only [ConLeche.Level.eval, ihu hu φ ψ, ihv hv φ ψ]

/-- Parameter-free expression syntax has the world's universe-support reading. -/
theorem Inv.universeClosed_of_read {W G Δ names en locals e x} (hi : Inv W G Δ names en)
    (read : Spec.ExprReads en.t en.env locals e x) :
    Terms.storedHasLevelParam x = false → UniverseClosed W e := by
  induction read with
  | bound hn => exact fun _ => .bound (hi.worldNode hn)
  | free hn _ => exact fun _ => .free (hi.worldNode hn)
  | sort hn hl =>
    intro hp
    have hl' := hl
    rw [← hi.world.nameKeys] at hl'
    exact .sort (hi.worldNode hn) (hi.world.level_of_read hl') (level_constant_of_no_param hp)
  | @const e n us nm levels hn hname hl =>
    intro hp
    have hargs : (Spec.universeIds us).mapM W.level = some (levels.map (fun u φ => u.eval φ)) := by
      generalize Spec.universeIds us = ids at hl ⊢
      clear hp hn hname
      induction hl with
      | nil => rfl
      | cons hu hus ih =>
        have hu' := hu
        rw [← hi.world.nameKeys] at hu'
        simp [hi.world.level_of_read hu', ih]
    apply UniverseClosed.const (hi.worldNode hn) hargs
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    apply level_constant_of_no_param
    have hp : levels.any ConLeche.Level.hasParam = false := hp
    exact Bool.eq_false_iff.mpr ((List.any_eq_false.mp hp) v hv)
  | app hn hf ha ihf iha =>
    exact fun hp => .app (hi.worldNode hn) (ihf (Bool.or_eq_false_iff.mp hp).1)
      (iha (Bool.or_eq_false_iff.mp hp).2)
  | lam hn hd hb ihd ihb =>
    exact fun hp => .lam (hi.worldNode hn) (ihd (Bool.or_eq_false_iff.mp hp).1)
      (ihb (Bool.or_eq_false_iff.mp hp).2)
  | pi hn hd hb ihd ihb =>
    exact fun hp => .pi (hi.worldNode hn) (ihd (Bool.or_eq_false_iff.mp hp).1)
      (ihb (Bool.or_eq_false_iff.mp hp).2)
  | letE hn ht hv hb iht ihv ihb =>
    intro hp
    obtain ⟨htv, hb⟩ := Bool.or_eq_false_iff.mp hp
    obtain ⟨ht, hv⟩ := Bool.or_eq_false_iff.mp htv
    exact .letE (hi.worldNode hn) (iht ht) (ihv hv) (ihb hb)
  | nat hn _ => exact fun _ => .nat (hi.worldNode hn)
  | str hn => exact fun _ => .str (hi.worldNode hn)
  | proj hn _ hs ihs => exact fun hp => .proj (hi.worldNode hn) (ihs hp)

/-- A stored expression avoids every de Bruijn index above its exact loose bound. -/
theorem Inv.avoids_of_bvarBound {W G Δ names en locals e x} (hi : Inv W G Δ names en)
    (read : Spec.ExprReads en.t en.env locals e x) :
    ∀ i, x.bvarBound ≤ i → Avoids W e i := by
  induction read with
  | bound hn =>
    intro i hb
    exact .bound (hi.worldNode hn) (by simp only [ConLeche.Expr.bvarBound] at hb; omega)
  | free hn _ => exact fun _ _ => .free (hi.worldNode hn)
  | sort hn _ => exact fun _ _ => .sort (hi.worldNode hn)
  | const hn _ _ => exact fun _ _ => .const (hi.worldNode hn)
  | nat hn _ => exact fun _ _ => .nat (hi.worldNode hn)
  | str hn => exact fun _ _ => .str (hi.worldNode hn)
  | app hn hf ha ihf iha =>
    intro i hb
    simp only [ConLeche.Expr.bvarBound] at hb
    exact .app (hi.worldNode hn) (ihf i (by omega)) (iha i (by omega))
  | lam hn hd hb ihd ihb =>
    intro i hh
    simp only [ConLeche.Expr.bvarBound] at hh
    exact .lam (hi.worldNode hn) (ihd i (by omega)) (ihb (i + 1) (by omega))
  | pi hn hd hb ihd ihb =>
    intro i hh
    simp only [ConLeche.Expr.bvarBound] at hh
    exact .pi (hi.worldNode hn) (ihd i (by omega)) (ihb (i + 1) (by omega))
  | letE hn ht hv hb iht ihv ihb =>
    intro i hh
    simp only [ConLeche.Expr.bvarBound] at hh
    exact .letE (hi.worldNode hn) (iht i (by omega)) (ihv i (by omega)) (ihb (i + 1) (by omega))
  | proj hn _ hs ihs => exact fun i hb => .proj (hi.worldNode hn) (ihs i hb)

/-- Closed monomorphic metadata supplies scope-independent full inference,
under universe support of the actual reduced string expansions. -/
theorem scopeIndependentInfer_of_stringExposureBT {W names}
    (hc : StringExposureUniverse W) : ScopeIndependentInferBT W names := by
  intro self view e G Δ hv hl hp hi Δ' ps sc σ T ht
  cases Result.ok_injective hv
  unfold nbe.View.loose at hl
  obtain ⟨lm, hlm, hl⟩ := bind_eq_ok hl
  have hloose := Result.ok_injective hl
  unfold nbe.View.polymorphic at hp
  obtain ⟨pm, hpm, hp⟩ := bind_eq_ok hp
  have hpoly := Result.ok_injective hp
  obtain ⟨locals, wf, nodes, metas, source, _⟩ := hi.termStore
  have hmeta := view_meta_stored metas hlm
  have hpmeta := view_meta_stored metas hpm
  cases hmeta.symm.trans hpmeta
  have he : e.val < (Spec.arenaData self.t.scope.nodes).length := by
    rw [wf.lengths]
    exact (List.getElem?_eq_some_iff.mp hmeta).1
  obtain ⟨x, hx⟩ := wf.reads e _ (List.getElem?_eq_getElem he)
  have hmetadata := wf.metadata e x _ hx hmeta
  apply ht.rescope_universeUnder hc ((hi.universeClosed_of_read hx (hmetadata.polymorphic.symm.trans hpoly)).under σ) ?_ ps sc
  intro i a hm _
  have hb : x.bvarBound = 0 := hmetadata.loose.symm.trans (congrArg UScalar.val hloose)
  exact (hi.avoids_of_bvarBound hx i (by omega)).not_mentions hm |>.elim

/-- String exposure support is needed only for worlds represented by an engine invariant. -/
theorem scopeIndependentInfer_of_representedStringExposureBT {W names}
    (hc : (∃ G Δ en, Inv W G Δ names en) → StringExposureUniverse W) :
    ScopeIndependentInferBT W names := by
  intro self view e G Δ hv hl hp hi
  exact scopeIndependentInfer_of_stringExposureBT (hc ⟨G, Δ, self, hi⟩)
    self view e G Δ hv hl hp hi

end Kernel.Proof.Nbe
