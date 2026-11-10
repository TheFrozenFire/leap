import Proof.Nbe.TracedCases
import Proof.Nbe.BinderTypeObstruction
import Proof.Nbe.ProvenanceClosure

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Provenance links recorded in a ghost trace

The fragment's links (`ProvT`) are the five kinds its cycle produces:
reflexive links of fragment values free of designated variables (`FragVal`),
tag variants of a link's endpoints, a rigid variable designated to an
argument (`des`) linked to it, a fresh rigid variable designated as a binder
linked to the other side's fresh rigid variable (the binders of two
certificates' fibres), and two recorded evaluations of one source occurrence
under environments whose mentioned cells are linked. An argument designation
names the generic argument's recorded checked type, and its link records the
generic argument's typing at that type, the type's conversion with the
designated variable's, and the link from the generic argument to the actual
one. A binder designation records nothing. The valuations give an argument
designation's checked type a meaning and relate the two binders' types
(`DesigTypes`), as the comparisons designating them establish.
Links carry their scope `M`, the depth of what they compare: a reflexive
link's code is below `M`, as every value a run at that depth touches is
(`Derives.occ`). With designations below a bound `K ≥ M` (`ArgBelow`), a
designation at a level from `K` on keeps every link a link, in the same scope
(`ProvT.extend`).
A link is indexed by the trace nodes it records, its **roots**: the nodes of
its recorded derivations and its sub-links' roots. Its support is the
support of its roots (`Trace.supp`), so evidence shared between links counts
once. Environments linked cell by cell (`CellsLinkedT`) record the union of
their cells' roots. -/

universe v

variable {V : Type v} [SetTheory V] {W : World} {tr : Trace}

/-- A recorded conversion in either orientation, at node `n`. -/
def ConvEitherT (W : World) (tr : Trace) (Δ : Ctx) (x y : CVal) (n : Nat) : Prop :=
  DerivesT W tr Δ (.conv x y) n ∨ DerivesT W tr Δ (.conv y x) n

/-- **A binder type recorded as its domain**: the domain itself, or a code
with a recorded conversion with it, at node `n`. -/
def BinderConvT (W : World) (tr : Trace) (Δ : Ctx) (A D : CVal) (S : Finset Nat) : Prop :=
  (A = D ∧ S = ∅) ∨ ∃ n, ConvEitherT W tr Δ A D n ∧ S = {n}

/-- **A certificate recorded in the ghost trace**, with its roots. Views are
selected only at λ types: a code that is not a λ type has the atom
certificate, which records nothing and means its denotation; a λ type has a Π
certificate, recording its domain and its instantiation at a rigid variable
above the code, or, as the result of an instantiation, the instantiation
certificate recording that instantiation. A Π certificate's binder type need
not be the domain: a recorded comparison of two Π-like codes (`convPi`)
instantiates both at one side's domain, and that instantiation certifies the
other side; its instantiation at its own domain is not recorded, so such a
certificate has no replacement of the same code. A Π certificate's
instantiation, its fibre's certificate and its binder conversion are recorded
apart, with disjoint supports: `Derives.traced` records every derivation with
fresh nodes, and a node recorded after a checkpoint depends only on nodes
after it (`Build.Ext`), so separately recorded derivations share no node.
The certificate records the
conversion of its binder type with the domain (`BinderConvT`), as the
comparison does: without it, the binder type fixes a meaning unrelated to the
domain (`BinderTypeObstruction.binder_type_changes_meaning`). -/
inductive ViewCertT.OK (W : World) (tr : Trace) (Δ : Ctx) : ViewCert → CVal → Finset Nat → Prop
  | atom {c} : ¬ c.IsLamType → ViewCertT.OK W tr Δ .atom c ∅
  | pi {P D k A β dc bc nD nβ SD Sβ Sc} : P.IsLamType → DerivesT W tr Δ (.dom P D) nD → P.Below k →
      A.Below k → BinderConvT W tr Δ A D Sc → DerivesT W tr Δ (.inst P (.rigidVar k A) β) nβ →
      ViewCertT.OK W tr Δ dc D SD → ViewCertT.OK W tr Δ bc β Sβ →
      Disjoint (tr.supp {nβ}) (tr.supp (SD ∪ Sβ ∪ Sc)) → Disjoint (tr.supp Sβ) (tr.supp Sc) →
      ViewCertT.OK W tr Δ (.pi D k A β dc bc) P (insert nD (insert nβ (SD ∪ Sβ ∪ Sc)))
  | inst {P cP a τ SP n} : τ.IsLamType → IsPi P → ViewCertT.OK W tr Δ cP P SP → ¬ a.IsLamType →
      (∀ d σ b, P = .pi d σ b → cP = .atom → ∀ i, ClosureMentions W d b i →
        ∃ c, σ.cell i = some c ∧ ¬ c.IsLamType) →
      DerivesT W tr Δ (.inst P a τ) n → ViewCertT.OK W tr Δ (.inst P cP a) τ (insert n SP)

theorem CVal.IsLamType.isPi {c : CVal} (h : c.IsLamType) : IsPi c := by
  cases c <;> simp_all [CVal.IsLamType, IsPi]

/-- A recorded certificate of a code that is not a λ type is the atom
certificate. -/
theorem ViewCertT.OK.atom_of_not {Δ κ c S} (h : ViewCertT.OK W tr Δ κ c S) (hc : ¬ c.IsLamType) :
    κ = .atom ∧ S = ∅ := by
  cases h with
  | atom => exact ⟨rfl, rfl⟩
  | pi hP => exact absurd hP hc
  | inst hτ => exact absurd hτ hc

/-- Through a recorded certificate, a code that is not a λ type means its
denotation. -/
theorem ViewCertT.OK.interp_atom {R : Reading V} {Δ κ c S θ X} (h : ViewCertT.OK W tr Δ κ c S)
    (hc : ¬ c.IsLamType) : Interp W R Δ κ θ c X ↔ ValDenotes W R Δ θ c X := by
  obtain ⟨rfl, -⟩ := h.atom_of_not hc
  exact Interp.atom_iff

/-- A recorded certificate fits its code. -/
theorem ViewCertT.OK.forget {Δ κ c S} (h : ViewCertT.OK W tr Δ κ c S) : ∃ w, ViewCert.OK W Δ κ c w := by
  induction h with
  | atom h => exact ⟨0, .atom h⟩
  | pi hP hD hPk hAk _ hβ _ _ _ _ ihD ihβ =>
    obtain ⟨_, sD⟩ := hD.derives.sized
    obtain ⟨_, sβ⟩ := hβ.derives.sized
    obtain ⟨_, oD⟩ := ihD
    obtain ⟨_, oβ⟩ := ihβ
    exact ⟨_, .pi (CVal.IsLamType.isPi hP) sD hPk hAk sβ oD oβ⟩
  | inst _ hP _ ha hcells hi ih =>
    obtain ⟨_, si⟩ := hi.derives.sized
    obtain ⟨_, oP⟩ := ih
    exact ⟨_, .inst hP oP ha hcells si⟩

/-- A certificate with no instantiation certificate in it: Π certificates at
every λ type it reaches. -/
def ViewCert.NoInst : ViewCert → Prop
  | .atom => True
  | .pi _ _ _ _ dc bc => dc.NoInst ∧ bc.NoInst
  | .inst .. => False

/-- A certificate whose binder types are complete codes that are not λ types. -/
def ViewCert.BindersComplete (W : World) : ViewCert → Prop
  | .atom => True
  | .pi _ _ A _ dc bc => ValComplete W A ∧ dc.BindersComplete W ∧ bc.BindersComplete W
  | .inst _ cP _ => cP.BindersComplete W

/-- **What a designation is**: a binder, or an argument whose generic checked
type is `ta`. -/
inductive Desig where
  | binder
  | arg (ta : CVal)

open Classical in
/-- The designation map with `(k, D)` set to `d`. -/
noncomputable def desSet (des : Nat → CVal → Option Desig) (k : Nat) (D : CVal) (d : Desig) :
    Nat → CVal → Option Desig :=
  fun k' D' => if k' = k ∧ D' = D then some d else des k' D'

theorem desSet_other {des : Nat → CVal → Option Desig} {k k' : Nat} {D D' : CVal} {d : Desig} (h : k' ≠ k) :
    desSet des k D d k' D' = des k' D' := by
  simp [desSet, h]

/-- **The fragment's λ domains**: bound variables and sorts. -/
inductive FragDom (W : World) : Std.U32 → Prop
  | bound {e i} : W.node e = some (.Bound i) → FragDom W e
  | sort {e j} : W.node e = some (.Sort j) → FragDom W e

/-- **The fragment's occurrences under a λ**: bound variables and λs of such
bodies, over fragment domains. -/
inductive FragUnder (W : World) : Std.U32 → Prop
  | bound {e i} : W.node e = some (.Bound i) → FragUnder W e
  | lam {e d b} : W.node e = some (.Lam d b) → FragDom W d → FragUnder W b → FragUnder W e

/-- **The fragment's closure bodies**: occurrences under a λ, and an
application of a bound variable to a bound variable at the top. -/
inductive FragTerm (W : World) : Std.U32 → Prop
  | under {e} : FragUnder W e → FragTerm W e
  | app {e f a i j} : W.node e = some (.App f a) → W.node f = some (.Bound i) → W.node a = some (.Bound j) →
      FragTerm W e

/-- **The fragment's evaluated occurrences**: closure bodies and λ domains. -/
def FragOcc (W : World) (e : Std.U32) : Prop := FragTerm W e ∨ FragDom W e

theorem FragUnder.lam_body {W : World} {e d b} (h : FragUnder W e) (hn : W.node e = some (.Lam d b)) :
    FragUnder W b := by
  cases h with
  | bound h' => rw [hn] at h'; cases h'
  | lam h' _ hb => rw [hn] at h'; cases h'; exact hb

theorem FragUnder.lam_dom {W : World} {e d b} (h : FragUnder W e) (hn : W.node e = some (.Lam d b)) :
    FragDom W d := by
  cases h with
  | bound h' => rw [hn] at h'; cases h'
  | lam h' hd _ => rw [hn] at h'; cases h'; exact hd

/-- **The fragment's values**: sorts, rigid variables of fragment values, and
closures of fragment λs over fragment values. -/
inductive FragVal (W : World) : CVal → Prop
  | sort {u} : FragVal W (.sort u)
  | rigid {k A} : FragVal W A → FragVal W (.rigidVar k A)
  | lam {d σ b} : FragDom W d → FragUnder W b →
      (∀ i c, ClosureMentions W d b i → σ.cell i = some c → FragVal W c) → FragVal W (.lam d σ b)

theorem FragTerm.lam_body {W : World} {e d b} (h : FragTerm W e) (hn : W.node e = some (.Lam d b)) :
    FragUnder W b := by
  cases h with
  | under h => exact h.lam_body hn
  | app h' => rw [hn] at h'; cases h'

theorem FragTerm.lam_dom {W : World} {e d b} (h : FragTerm W e) (hn : W.node e = some (.Lam d b)) :
    FragDom W d := by
  cases h with
  | under h => exact h.lam_dom hn
  | app h' => rw [hn] at h'; cases h'

/-- **Provenance links recorded in a ghost trace**, with their roots. -/
inductive ProvT (W : World) (tr : Trace) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (des : Nat → CVal → Option Desig)
    (M : Nat) : CVal → CVal → Finset Nat → Prop
  | refl {c} : c.Below M → DesigFresh arg c → FragVal W c → ProvT W tr Δ arg des M c c ∅
  | variant {c₀ c c' S} : ProvT W tr Δ arg des M c₀ c S → TagVariant W.ClassFits c c' →
      ProvT W tr Δ arg des M c₀ c' S
  | variantL {c₀ c₀' c S} : ProvT W tr Δ arg des M c₀ c S → TagVariant W.ClassFits c₀ c₀' →
      ProvT W tr Δ arg des M c₀' c S
  | rigidArg {k D a c₀ ta g ps sc nt nc S} : arg k D = some a → des k D = some (.arg ta) →
      ProvT W tr Δ arg des M c₀ a S → ValComplete W c₀ → DerivesT W tr (Δ.rescope ps sc) (.vtype g c₀ ta) nt →
      ValComplete W D → ValComplete W ta → (∀ l ty, Occ W ta l ty → ty.Below l) → ConvEitherT W tr Δ D ta nc →
      Disjoint (tr.supp {nt}) (tr.supp S) → ProvT W tr Δ arg des M (.rigidVar k D) a (insert nt (insert nc S))
  | binder {k A k' A'} : des k A = some .binder → arg k A = some (.rigidVar k' A') → ValComplete W A →
      ValComplete W A' →
      ProvT W tr Δ arg des M (.rigidVar k A) (.rigidVar k' A') ∅
  | sameOcc {σ σ' : CEnv} {e c c' ps sc ps' sc' n n' S} {Sf : Nat → Finset Nat} : FragOcc W e →
      σ.subst = σ'.subst →
      (∀ i, Mentions W e i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) →
      (∀ i c₀ c₀', Mentions W e i → σ.cell i = some c₀ → σ'.cell i = some c₀' →
        ProvT W tr Δ arg des M c₀ c₀' (Sf i)) → (∀ i, Mentions W e i → Sf i ⊆ S) →
      DerivesT W tr (Δ.rescope ps sc) (.eval σ e c) n → DerivesT W tr (Δ.rescope ps' sc') (.eval σ' e c') n' →
      ProvT W tr Δ arg des M c c' (insert n (insert n' S))

/-- Two environments have the same cells on what `m` selects, linked by
recorded links whose roots lie in `S`. -/
def CellsLinkedT (W : World) (tr : Trace) (Δ : Ctx) (arg : Nat → CVal → Option CVal)
    (des : Nat → CVal → Option Desig) (M : Nat) (m : Nat → Prop) (σ σ' : CEnv) (S : Finset Nat) : Prop :=
  σ.subst = σ'.subst ∧ (∀ i, m i → ((σ.cell i).isSome ↔ (σ'.cell i).isSome)) ∧
    ∀ i c c', m i → σ.cell i = some c → σ'.cell i = some c' → ∃ S₀, S₀ ⊆ S ∧ ProvT W tr Δ arg des M c c' S₀

theorem CellsLinkedT.mono {Δ arg des K m σ σ' S S'} (h : CellsLinkedT W tr Δ arg des K m σ σ' S) (hS : S ⊆ S') :
    CellsLinkedT W tr Δ arg des K m σ σ' S' :=
  ⟨h.1, h.2.1, fun i c c' hm hc hc' => (h.2.2 i c c' hm hc hc').imp fun _ h => ⟨h.1.trans hS, h.2⟩⟩

theorem CellsLinkedT.restrict {Δ arg des K m m' σ σ' S} (h : CellsLinkedT W tr Δ arg des K m σ σ' S)
    (hm : ∀ i, m' i → m i) : CellsLinkedT W tr Δ arg des K m' σ σ' S :=
  ⟨h.1, fun i hi => h.2.1 i (hm i hi), fun i c c' hi hc hc' => h.2.2 i c c' (hm i hi) hc hc'⟩

/-- Equal environments of cells free of designated variables are linked
without evidence. -/
theorem CellsLinkedT.of_eq {Δ arg des K m} (σ : CEnv) (hK : σ.Below K)
    (hf : ∀ i c, σ.cell i = some c → DesigFresh arg c) (hv : ∀ i c, m i → σ.cell i = some c → FragVal W c) :
    CellsLinkedT W tr Δ arg des K m σ σ ∅ :=
  ⟨rfl, fun _ _ => Iff.rfl, fun i c c' hm h h' => by
    rw [h] at h'; cases h'; exact ⟨∅, le_refl _, .refl (hK.cell h) (hf i c h) (hv i c hm h)⟩⟩

/-- Links extend across a tag variant of the target environment, cell by cell. -/
theorem CellsLinkedT.variantR {Δ arg des K m} {σ σ' σ'' : CEnv} {S : Finset Nat}
    (h : CellsLinkedT W tr Δ arg des K m σ σ' S) (hv : CEnv.TagVariant W.ClassFits σ' σ'') :
    CellsLinkedT W tr Δ arg des K m σ σ'' S := by
  refine ⟨h.1.trans (CEnv.TagVariant.subst_eq hv), fun i hm => ?_, fun i c₀ c'' hm h₀ h'' => ?_⟩
  · rw [h.2.1 i hm]
    exact ⟨fun hs => CEnv.TagVariant.cell_isSome hv hs, fun hs => CEnv.TagVariant.cell_isSome (TagRel.symm hv) hs⟩
  · obtain ⟨c', h', hc⟩ := CEnv.TagVariant.cell_rev hv h''
    obtain ⟨S₀, hS, hp⟩ := h.2.2 i c₀ c' hm h₀ h'
    exact ⟨S₀, hS, .variant hp hc⟩

/-- **A recorded same-occurrence link from linked environments**: the two
evaluations' nodes and the cells' roots. -/
theorem ProvT.sameOcc_of_links {Δ arg des K} {σ σ' : CEnv} {e c c' ps sc ps' sc' n n' S}
    (hfo : FragOcc W e) (hl : CellsLinkedT W tr Δ arg des K (Mentions W e) σ σ' S)
    (he : DerivesT W tr (Δ.rescope ps sc) (.eval σ e c) n)
    (he' : DerivesT W tr (Δ.rescope ps' sc') (.eval σ' e c') n') :
    ProvT W tr Δ arg des K c c' (insert n (insert n' S)) := by
  classical
  let P : Nat → Finset Nat → Prop := fun i S₀ => S₀ ⊆ S ∧ ∀ c₀ c₀', Mentions W e i → σ.cell i = some c₀ →
    σ'.cell i = some c₀' → ProvT W tr Δ arg des K c₀ c₀' S₀
  let Sf : Nat → Finset Nat := fun i => if h : ∃ S₀, P i S₀ then Classical.choose h else ∅
  have hP : ∀ i, (∃ S₀, P i S₀) → P i (Sf i) := fun i h => by
    simp only [Sf, dif_pos h]; exact Classical.choose_spec h
  have hex : ∀ i, Mentions W e i → ∃ S₀, P i S₀ := by
    intro i hm
    rcases hc : σ.cell i with _ | c₀
    · exact ⟨∅, Finset.empty_subset _, fun _ _ _ h => by rw [hc] at h; cases h⟩
    · rcases hc' : σ'.cell i with _ | c₀'
      · exact ⟨∅, Finset.empty_subset _, fun _ _ _ _ h => by rw [hc'] at h; cases h⟩
      · obtain ⟨S₀, hS, hp⟩ := hl.2.2 i c₀ c₀' hm hc hc'
        exact ⟨S₀, hS, fun a a' _ ha ha' => by
          rw [hc] at ha; rw [hc'] at ha'; cases ha; cases ha'; exact hp⟩
  exact .sameOcc (Sf := Sf) hfo hl.1 hl.2.1 (fun i c₀ c₀' hm h₀ h₀' => (hP i (hex i hm)).2 c₀ c₀' hm h₀ h₀')
    (fun i hm => (hP i (hex i hm)).1) he he'

/-- **Designations below a level**: designated variables, their types and
their arguments. -/
def ArgBelow (arg : Nat → CVal → Option CVal) (K : Nat) : Prop :=
  ∀ k D a, arg k D = some a → k < K ∧ D.Below K ∧ a.Below K

theorem ArgBelow.mono {arg K K'} (h : ArgBelow arg K) (hK : K ≤ K') : ArgBelow arg K' :=
  fun k D a ha => (h k D a ha).imp (by omega) fun h => ⟨h.1.mono hK, h.2.mono hK⟩

/-- **A designation from the designation bound on keeps every link a link**,
in the same scope, with at least the binder designations. -/
theorem ProvT.extend {Δ arg des des' M K k₀ D₀ a₀} (harg : ArgBelow arg K) (hMK : M ≤ K) (hk : K ≤ k₀)
    (hdes : ∀ k A, k < K → des' k A = des k A) :
    ∀ {x y S}, ProvT W tr Δ arg des M x y S → ProvT W tr Δ (desigSet arg k₀ D₀ a₀) des' M x y S := by
  intro x y S h
  induction h with
  | refl hb hf hv => exact .refl hb (hf.set (hb.fresh (hMK.trans hk))) hv
  | variant _ hv ih => exact .variant ih hv
  | variantL _ hv ih => exact .variantL ih hv
  | rigidArg ha hd _ hc₀ ht hD hta hw hc hdj ih =>
    have hne := (harg _ _ _ ha).1
    exact .rigidArg (by rw [desigSet_other (by omega)]; exact ha) (by rw [hdes _ _ hne]; exact hd) ih hc₀ ht hD hta
      hw hc hdj
  | binder hB ha hA hA' =>
    have hne := (harg _ _ _ ha).1
    exact .binder (by rw [hdes _ _ hne]; exact hB) (by rw [desigSet_other (by omega)]; exact ha) hA hA'
  | sameOcc hfo hs hcells _ hSf he he' ih => exact .sameOcc hfo hs hcells ih hSf he he'

/-- Linked environments stay linked under a designation from the designation
bound on. -/
theorem CellsLinkedT.extend {Δ arg des des' M K k₀ D₀ a₀ m σ σ' S} (harg : ArgBelow arg K) (hMK : M ≤ K)
    (hk : K ≤ k₀) (hdes : ∀ k A, k < K → des' k A = des k A) (h : CellsLinkedT W tr Δ arg des M m σ σ' S) :
    CellsLinkedT W tr Δ (desigSet arg k₀ D₀ a₀) des' M m σ σ' S :=
  ⟨h.1, h.2.1, fun i c c' hm hc hc' => (h.2.2 i c c' hm hc hc').imp fun _ h =>
    ⟨h.1, ProvT.extend harg hMK hk hdes h.2⟩⟩

end Kernel.Proof.Nbe
