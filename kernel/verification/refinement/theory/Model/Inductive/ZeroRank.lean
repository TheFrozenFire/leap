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

end Model
