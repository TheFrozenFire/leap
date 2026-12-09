module

public import Model.Inductive.ZeroGraph
public import Model.Inductive.CtorValidProof

/-!
# The rank of the zero graph (milestone 1c §5, `zero-graph.md` §§3–7)

Recursive targets of the certificate (`recTarget_sib`, `recTarget_aux`), the rank of an
all-ordinary or nested registry, the IH slots of the block (`zero_ihChild`), and the assembly of
nested support (`block_supported`).
-/

@[expose] public section

namespace Model

open Metalean CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead DExpr univCopy)

/-! ### 1. Generic transport along equal signatures -/

theorem roleCoord_ind_congr {ζ : Sigs} {J₁ J₂ : IndSig} (hJ : J₁ = J₂)
    {η₁ : Head ζ (.inductive J₁)} {η₂ : Head ζ (.inductive J₂)} (hη : HEq η₁ η₂)
    {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts} (hs : HEq s₁ s₂) :
    (RoleCoord.ind η₁ s₁ : RoleCoord (ζ := ζ)) = .ind η₂ s₂ := by
  subst hJ; cases hη; cases hs; rfl

theorem sortIdx_inl_of_heq {J₁ J₂ : IndSig} (hJ : J₁ = J₂) {x : J₁.SortIdx} {t : Fin J₂.nsorts}
    (h : HEq x (Sum.inl t : J₂.SortIdx)) : ∃ t' : Fin J₁.nsorts, x = .inl t' ∧ HEq t' t := by
  subst hJ; cases h; exact ⟨t, rfl, HEq.rfl⟩

theorem sortIdx_inr_of_heq {J₁ J₂ : IndSig} (hJ : J₁ = J₂) {x : J₁.SortIdx} {t : Fin J₂.nnested}
    (h : HEq x (Sum.inr t : J₂.SortIdx)) : ∃ t' : Fin J₁.nnested, x = .inr t' ∧ HEq t' t := by
  subst hJ; cases h; exact ⟨t, rfl, HEq.rfl⟩

theorem fin_val_of_heq {n m : Nat} (h : n = m) {x : Fin n} {y : Fin m} (hxy : HEq x y) :
    x.val = y.val := by
  subst h; cases hxy; rfl

section StateTransport

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

/-- The recursive target of a constructor field, read across a `StateEqNoRec`. -/
theorem StateEqNoRec.recursiveTarget_heq {st₁ st₂ : NestedState E₀ I}
    (h : StateEqNoRec E₀ I st₁ st₂) (c : Fin (st₁.sig.nctors st₁.sort))
    (r : Fin (st₁.sig.ctors st₁.sort c).nrecFields) :
    HEq ((st₁.sig.ctors st₁.sort c).recursiveTarget r)
      ((st₂.sig.ctors st₂.sort (c.cast h.nctors_eq)).recursiveTarget (r.cast (h.nrecFields_eq c))) := by
  obtain ⟨_, rfl, _⟩ := h; rfl

end StateTransport

/-- An installation of a head, read at a head equal to it up to its signature. -/
def Installed.transport {P : Pred} {J₁ J₂ : IndSig} {η₁ : Head P.ζ (.inductive J₁)}
    {η₂ : Head P.ζ (.inductive J₂)} (hJ : J₁ = J₂) (hη : HEq η₁ η₂) (i : Installed P η₁) :
    Installed P η₂ where
  P₀ := i.P₀
  b := i.b
  syn := i.syn
  rs := i.rs
  bev := i.bev
  ext := i.ext
  sig_eq := i.sig_eq.trans hJ
  layout := i.layout
  rows_sub := i.rows_sub
  head_eq := by subst hJ; cases hη; exact i.head_eq
  roles := i.roles

/-! ### 2. Entries are determined by their keys -/

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

theorem entry_eq_of_key {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {e₁ e₂ : Fin syn.registry.length}
    (hocc : (syn.registry[e₁]).key.containerOcc = (syn.registry[e₂]).key.containerOcc)
    (hsort : (syn.registry[e₁]).key.containerSort = (syn.registry[e₂]).key.containerSort)
    (hlev : (syn.registry[e₁]).key.rawLevels = (syn.registry[e₂]).key.rawLevels)
    (hpar : (syn.registry[e₁]).key.abstractedParams = (syn.registry[e₂]).key.abstractedParams) :
    e₁ = e₂ := by
  have hk : (syn.registry[e₁]).key = (syn.registry[e₂]).key := by
    revert hocc hsort hlev hpar
    rcases (syn.registry[e₁]).key with ⟨o₁, s₁, l₁, p₁⟩
    rcases (syn.registry[e₂]).key with ⟨o₂, s₂, l₂, p₂⟩
    intro h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  exact key_index_unique (registry_keys_nodup hlay) hk rfl

/-- Two entries with one container head and sort and one key level and parameter list are equal. -/
theorem entry_eq_of_state (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) {e₁ e₂ : Fin syn.registry.length}
    (hJ : (bev.entry e₁).J = (bev.entry e₂).J) (hη : HEq (bev.entry e₁).η (bev.entry e₂).η)
    (hs : HEq (bev.entry e₁).sort (bev.entry e₂).sort)
    (hlev : (syn.registry[e₁]).key.rawLevels = (syn.registry[e₂]).key.rawLevels)
    (hpar : (syn.registry[e₁]).key.abstractedParams = (syn.registry[e₂]).key.abstractedParams) :
    e₁ = e₂ := by
  have hc₁ := (bev.reads.2.2.2.2.2.1 e₁).1
  have hc₂ := (bev.reads.2.2.2.2.2.1 e₂).1
  rw [roleCoord_ind_congr hJ hη hs] at hc₁
  have hocc := P.ρ.coordInj _ _ _ hc₁ hc₂
  have hsort : (syn.registry[e₁]).key.containerSort = (syn.registry[e₂]).key.containerSort := by
    rw [← (group_of_entry P b syn bev hprov gp e₁).2.2, ← (group_of_entry P b syn bev hprov gp e₂).2.2]
    exact fin_val_of_heq (congrArg IndSig.nsorts hJ) hs
  exact entry_eq_of_key P b syn hlay hocc hsort hlev hpar

/-! ### 3. Recursive targets of primary family members -/

theorem group_levels_eq (gp : GroupPartition P.rows syn.registry) {e₁ e₂ : Fin syn.registry.length}
    (hg : gp.groupOf e₁ = gp.groupOf e₂) :
    (syn.registry[e₁]).key.rawLevels = (syn.registry[e₂]).key.rawLevels ∧
    (syn.registry[e₁]).key.abstractedParams = (syn.registry[e₂]).key.abstractedParams := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₁, hp₁⟩ := gp.entriesOK e₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₂, hp₂⟩ := gp.entriesOK e₂
  exact ⟨by rw [hl₁, hl₂, hg], by rw [hp₁, hp₂, hg]⟩

/-- A native recursive field of a member of `k₀`'s family that targets a sibling sort `t` targets
the entry of `k₀`'s group at `t`. -/
theorem recTarget_sib (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) {k₀ k : Fin syn.registry.length}
    (s₁ : Fin (bev.entry k₀).J.nsorts)
    (hSk : StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev k)
      ((nestedStates P b syn bev k₀).fam (.inl s₁)))
    (hgk : gp.groupOf k = gp.groupOf k₀)
    (c : Fin ((nestedStates P b syn bev k).sig.nctors (nestedStates P b syn bev k).sort))
    (r_k : Fin (((nestedStates P b syn bev k).sig.ctors (nestedStates P b syn bev k).sort c).nrecFields))
    (t : Fin (bev.entry k₀).J.nsorts)
    (ht : ((((nestedStates P b syn bev k₀).fam (.inl s₁)).sig.ctors
        ((nestedStates P b syn bev k₀).fam (.inl s₁)).sort (c.cast hSk.nctors_eq)).recursiveTarget
          (r_k.cast (hSk.nrecFields_eq c))) = .inl t) :
    (nestedCtorValid hlay bev hprov k c).recTargetIdx r_k = sibEntry P b syn bev hprov gp k₀ t := by
  have hrt := StateEqNoRec.recursiveTarget_heq hSk c r_k
  rw [ht] at hrt
  obtain ⟨t', ht', htt⟩ := sortIdx_inl_of_heq hSk.sig_eq hrt
  have hm := (nestedCtorValid hlay bev hprov k c).recTargetMatch r_k
  unfold NestedRecTargetMatches at hm
  rw [ht'] at hm
  have hsib := sibEntry_state P b syn bev hprov gp k₀ t
  obtain ⟨_, hlev, hpar⟩ := cert_rec_key_sibling hlay bev hprov k c r_k t' ht'
  obtain ⟨hsg, _⟩ := sibEntry_spec P b syn bev hprov gp k₀ t
  obtain ⟨hl, hp⟩ := group_levels_eq P b syn gp (hgk.trans hsg.symm)
  exact entry_eq_of_state P b syn bev hprov hlay gp
    (hm.sig_eq.trans (hSk.sig_eq.trans hsib.sig_eq.symm))
    (hm.head_heq.trans (hSk.head_heq.trans hsib.head_heq.symm))
    (hm.sort_heq.trans (htt.trans hsib.sort_heq.symm))
    (hlev.trans hl) (hpar.trans hp)

/-- A native recursive field of a member of `k₀`'s family that targets an auxiliary sort `a₁` of
the container targets the family image of `a₁`. -/
theorem recTarget_aux (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    {k₀ k : Fin syn.registry.length} (i : Installed P (bev.entry k₀).η)
    (F : FamilyMap P b syn bev gp pos k₀ i)
    (s₁ : Fin (bev.entry k₀).J.nsorts)
    (hSk : StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev k)
      ((nestedStates P b syn bev k₀).fam (.inl s₁)))
    (hgk : gp.groupOf k = gp.groupOf k₀)
    (c : Fin ((nestedStates P b syn bev k).sig.nctors (nestedStates P b syn bev k).sort))
    (r_k : Fin (((nestedStates P b syn bev k).sig.ctors (nestedStates P b syn bev k).sort c).nrecFields))
    (a₁ : Fin (bev.entry k₀).J.nnested)
    (ht : ((((nestedStates P b syn bev k₀).fam (.inl s₁)).sig.ctors
        ((nestedStates P b syn bev k₀).fam (.inl s₁)).sort (c.cast hSk.nctors_eq)).recursiveTarget
          (r_k.cast (hSk.nrecFields_eq c))) = .inr a₁) :
    (nestedCtorValid hlay bev hprov k c).recTargetIdx r_k = F.famAux (a₁.cast (installed_dims i).2) := by
  have hrt := StateEqNoRec.recursiveTarget_heq hSk c r_k
  rw [ht] at hrt
  obtain ⟨a₁', ht', haa⟩ := sortIdx_inr_of_heq hSk.sig_eq hrt
  have hka := cert_rec_key_aux_spec hlay bev hprov k c r_k a₁' ht'
    (i.transport hSk.sig_eq.symm hSk.head_heq.symm)
  dsimp only [Installed.transport] at hka
  have hval : a₁'.val = a₁.val := fin_val_of_heq (congrArg IndSig.nnested hSk.sig_eq) haa
  have h₁ : a₁'.val < i.syn.registry.length := by rw [hval, ← (installed_dims i).2]; exact a₁.isLt
  have h₂ : a₁.val < i.syn.registry.length := by rw [← (installed_dims i).2]; exact a₁.isLt
  have hkey : (i.syn.registry[a₁'.val]'h₁).key = (i.syn.registry[a₁.val]'h₂).key := by
    simp only [hval]
  obtain ⟨hocc₁, hsort₁, ⟨ls₁, hm₁, hl₁⟩, ⟨ps₁, hp₁, hpp₁⟩⟩ := hka
  obtain ⟨hocc₂, hsort₂, ⟨ls₂, hm₂, hl₂⟩, ⟨ps₂, hp₂, hpp₂⟩⟩ := F.key (a₁.cast (installed_dims i).2)
  obtain ⟨hl, hp⟩ := group_levels_eq P b syn gp hgk
  have hm₁' : (i.syn.registry[a₁.val]'h₂).key.rawLevels.mapM
      (fun u => (univCopy i.syn.universes (syn.registry[k₀]).key.rawLevels u).map (·.1)) = some ls₁ := by
    rw [← hkey, ← hl]; exact hm₁
  have hp₁' : (i.syn.registry[a₁.val]'h₂).key.abstractedParams.mapM
      (fun q => (DExpr.copyLevels i.syn.universes (syn.registry[k₀]).key.rawLevels q).map
        (DExpr.instTerms (syn.registry[k₀]).key.abstractedParams 0)) = some ps₁ := by
    rw [← hkey, ← hl, ← hp]; exact hp₁
  have hls := mapM_det hm₁' hm₂
  have hps := mapM_det hp₁' hp₂
  have hocc : (i.syn.registry[a₁'.val]'h₁).key.containerOcc = (i.syn.registry[a₁.val]'h₂).key.containerOcc :=
    congrArg (·.containerOcc) hkey
  have hsort : (i.syn.registry[a₁'.val]'h₁).key.containerSort =
      (i.syn.registry[a₁.val]'h₂).key.containerSort :=
    congrArg (·.containerSort) hkey
  exact entry_eq_of_key P b syn hlay (hocc₁.trans (hocc.trans hocc₂.symm))
    (hsort₁.trans (hsort.trans hsort₂.symm))
    (hl₁.trans (hls.trans hl₂.symm)) (hpp₁.trans (hps.trans hpp₂.symm))

/-! ### 4. A child edge of an ordinary group leaves the group -/

section NoChild

theorem sizeOf_le_apps_zr (f : OpenTerm) : ∀ (xs : List OpenTerm), sizeOf f ≤ sizeOf (f.apps xs)
  | [] => Nat.le_refl _
  | x :: xs => by
    have h1 := sizeOf_le_apps_zr (.app f x) xs
    have h2 : sizeOf f < sizeOf (OpenTermH.app f x) := by simp only [OpenTermH.app.sizeOf_spec]; omega
    change sizeOf f ≤ sizeOf ((OpenTermH.app f x).apps xs)
    omega

theorem sizeOf_lt_apps_zr (f : OpenTerm) {xs : List OpenTerm}
    {x : OpenTerm} (hx : x ∈ xs) : sizeOf x < sizeOf (f.apps xs) := by
  induction xs generalizing f with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · have h1 := sizeOf_le_apps_zr (.app f x) ys
      have h2 : sizeOf x < sizeOf (OpenTermH.app f x) := by simp only [OpenTermH.app.sizeOf_spec]; omega
      change sizeOf x < sizeOf ((OpenTermH.app f x).apps ys)
      omega
    · exact ih (.app f y) hy

theorem OpenTermH.spine_apps_gen {Hd : Type} :
    ∀ (xs : List (OpenTermH Hd)) (f : OpenTermH Hd), (f.apps xs).spine = (f.spine.1, f.spine.2 ++ xs)
  | [], f => by simp [OpenTermH.apps]
  | x :: xs, f => by
    change ((OpenTermH.app f x).apps xs).spine = _
    rw [OpenTermH.spine_apps_gen xs]
    simp [OpenTermH.spine]

/-- A spine argument is smaller than its term. -/
theorem sizeOf_lt_of_mem_spine (e : OpenTerm) {x : OpenTerm} (hx : x ∈ e.spine.2) :
    sizeOf x < sizeOf e := by
  have h := sizeOf_lt_apps_zr e.spine.1 hx
  rwa [← OpenTermH.apps_spine e] at h

/-- `t` occurs in `e` as a subterm satisfying `Q`. -/
inductive HasSub (Q : OpenTerm → Prop) : OpenTerm → Prop
  | here {e} : Q e → HasSub Q e
  | appL {f a} : HasSub Q f → HasSub Q (.app f a)
  | appR {f a} : HasSub Q a → HasSub Q (.app f a)
  | lamL {t b} : HasSub Q t → HasSub Q (.lam t b)
  | lamR {t b} : HasSub Q b → HasSub Q (.lam t b)
  | piL {t b} : HasSub Q t → HasSub Q (.pi t b)
  | piR {t b} : HasSub Q b → HasSub Q (.pi t b)
  | letT {t v b} : HasSub Q t → HasSub Q (.letE t v b)
  | letV {t v b} : HasSub Q v → HasSub Q (.letE t v b)
  | letB {t v b} : HasSub Q b → HasSub Q (.letE t v b)
  | proj {o i s} : HasSub Q s → HasSub Q (.proj o i s)

theorem HasSub.apps_fn {Q : OpenTerm → Prop} :
    ∀ (xs : List OpenTerm) {f : OpenTerm}, HasSub Q f → HasSub Q (f.apps xs)
  | [], _, h => h
  | _ :: xs, _, h => HasSub.apps_fn xs (.appL h)

theorem HasSub.apps_arg {Q : OpenTerm → Prop} :
    ∀ (xs : List OpenTerm) (f : OpenTerm) {x : OpenTerm}, x ∈ xs → HasSub Q x → HasSub Q (f.apps xs)
  | [], _, _, hx, _ => by cases hx
  | y :: ys, f, x, hx, h => by
    rcases List.mem_cons.mp hx with rfl | hy
    · exact HasSub.apps_fn ys (.appR h)
    · exact HasSub.apps_arg ys (.app f y) hy h

/-- A `Q`-subterm whose arguments all are larger than `q` is larger than `q`. -/
theorem HasSub.size_lt {Q : OpenTerm → Prop} {q : OpenTerm}
    (hQ : ∀ t, Q t → sizeOf q < sizeOf t) : ∀ {e : OpenTerm}, HasSub Q e → sizeOf q < sizeOf e := by
  intro e h
  induction h with
  | here h => exact hQ _ h
  | appL _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.app.sizeOf_spec]; omega)
  | appR _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.app.sizeOf_spec]; omega)
  | lamL _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.lam.sizeOf_spec]; omega)
  | lamR _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.lam.sizeOf_spec]; omega)
  | piL _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.pi.sizeOf_spec]; omega)
  | piR _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.pi.sizeOf_spec]; omega)
  | letT _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.letE.sizeOf_spec]; omega)
  | letV _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.letE.sizeOf_spec]; omega)
  | letB _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.letE.sizeOf_spec]; omega)
  | proj _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.proj.sizeOf_spec]; omega)

/-- A private head at the end of a canonical walk was already in the walked term. -/
theorem canonWalk_mentionsHd_back {rows₀ : List Row} {unary binary : List Name} {x z : OpenTerm}
    {bs : List OpenBinderT} (k : Nat) (hw : CanonWalk rows₀ unary binary x bs z)
    (hz : z.MentionsHd (.priv k)) : x.MentionsHd (.priv k) := by
  induction hw with
  | done => exact hz
  | expose hexp _ ih =>
    rename_i x y _ _
    have hy := ih hz
    rcases hexp with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
        ⟨n, us, rest, r, v, hdef, hsp, _, _, _, _, _, _, rfl⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · rcases OpenTermH.mentionsHd_substOne h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨v, by simp, h2⟩
      · exact Or.inr ⟨y, by simp [hy], h1⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · rcases OpenTermH.mentionsHd_substOne h1 with h2 | h2
        · exact Or.inl (Or.inr (Or.inr h2))
        · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inr ⟨y, hy, h1⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · exact absurd (OpenTermH.mentionsHd_substLevels h1) (Term.toOpen_not_mentions_priv k v)
      · exact Or.inr ⟨y, hy, h1⟩
  | peel _ _ ih =>
    rcases OpenTermH.mentionsHd_substOne (ih hz) with h1 | h1
    · exact Or.inr h1
    · exact h1.elim

/-- The replacement of entry `k` at the root of a term. -/
def IsHitAt (ps : List OpenTerm) (occ : Name) (t : OpenTerm) : Prop :=
  ∃ ls rest, t.spine = (.const (.name occ) ls, ps ++ rest)

/-- A private head in a partially replaced term comes from a replaced occurrence or was there. -/
theorem partialRepl_priv_source {Pb : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    (k : Fin reg.length) {s b : OpenTerm} (h : PartialRepl Pb lsB reg s b)
    (hm : b.MentionsHd (.priv k.val)) :
    s.MentionsHd (.priv k.val) ∨
      HasSub (IsHitAt (reg[k].key.abstractedParams.map (dexprOpenAt Pb)) reg[k].key.containerOcc) s := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b hrest =>
    let sTerm := (OpenTermH.const (.name reg[a].key.containerOcc) (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
      (reg[a].key.abstractedParams.map (dexprOpenAt Pb) ++ rest_s)
    have hgo : ∀ {rs rb : List OpenTerm}, List.Forall₂ (PartialRepl Pb lsB reg) rs rb →
        (∀ x ∈ rs, x ∈ rest_s) →
        (∀ x ∈ rs, sizeOf x < sizeOf sTerm) →
        ∀ y ∈ rb, y.MentionsHd (.priv k.val) →
          ∃ x ∈ rest_s, x.MentionsHd (.priv k.val) ∨
            HasSub (IsHitAt (reg[k].key.abstractedParams.map (dexprOpenAt Pb)) reg[k].key.containerOcc) x := by
      intro rs rb hfa
      induction hfa with
      | nil => intro _ _ y hy; cases hy
      | @cons x y xs ys hr _ ih =>
        intro hsub hsz y' hy' hm'
        rcases List.mem_cons.mp hy' with rfl | hy''
        · have hlt := hsz x (List.mem_cons_self ..)
          exact ⟨x, hsub x (List.mem_cons_self ..), partialRepl_priv_source k hr hm'⟩
        · exact ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
            (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) y' hy'' hm'
    rcases OpenTermH.mentionsHd_apps _ _ hm with h1 | ⟨y, hy, h1⟩
    · have hak : a = k := Fin.ext (by simpa [OpenTermH.MentionsHd] using h1)
      subst hak
      refine Or.inr (.here ⟨reg[a].key.rawLevels.map ULevel.ofRaw, rest_s, ?_⟩)
      rw [OpenTermH.spine_apps_gen]
      simp [OpenTermH.spine]
    · rcases List.mem_append.mp hy with hv | hr
      · exfalso
        simp only [OpenTermH.vars, List.mem_map] at hv
        obtain ⟨_, _, rfl⟩ := hv
        exact h1
      · obtain ⟨x, hx, hx'⟩ := hgo hrest (fun x hx => hx)
          (fun x hx => sizeOf_lt_apps_zr _ (List.mem_append_right _ hx)) y hr h1
        rcases hx' with hx' | hx'
        · exact Or.inl (OpenTermH.mentionsHd_apps_of _ _ (Or.inr ⟨x, List.mem_append_right _ hx, hx'⟩))
        · exact Or.inr (HasSub.apps_arg _ _ (List.mem_append_right _ hx) hx')
  | .bound | .free | .sort | .const | .natLit | .strLit => exact Or.inl hm
  | .app hf ha =>
    rcases hm with hm | hm
    · rcases partialRepl_priv_source k hf hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.appL h)
    · rcases partialRepl_priv_source k ha hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.appR h)
  | .lam ht hb =>
    rcases hm with hm | hm
    · rcases partialRepl_priv_source k ht hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.lamL h)
    · rcases partialRepl_priv_source k hb hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.lamR h)
  | .pi ht hb =>
    rcases hm with hm | hm
    · rcases partialRepl_priv_source k ht hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.piL h)
    · rcases partialRepl_priv_source k hb hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.piR h)
  | .letE ht hv hb =>
    rcases hm with hm | hm | hm
    · rcases partialRepl_priv_source k ht hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.letT h)
    · rcases partialRepl_priv_source k hv hm with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (.letV h)
    · rcases partialRepl_priv_source k hb hm with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (.letB h)
  | .proj hs =>
    rcases hm with hm | hm
    · exact Or.inl (Or.inl hm)
    · rcases partialRepl_priv_source k hs hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.proj h)
termination_by sizeOf s

end NoChild

end Model
