import Proof.Nbe.OriginLevels
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

/-! # Full inference at instances of the support order, rule by rule

Each case proves `InferSoundT`'s conclusion for one inference rule, from the
claims strictly below the instance its consumer supplies.
- **a sort** (`InferSoundT.sort_case`): the inferred type is the next
  universe, which is not a λ type, so its descriptor is the atom; a sort
  term denotes its universe, a member of the next one;
- **a bound variable bound by a binder** (`InferSoundT.bound_binder_case`): the
  cell is the binder's rigid variable, whose recorded value type is its
  domain, not a λ type; its value lies in the domain's designated meaning,
  a type, which is every denotation of the complete domain;
- **a free variable** (`InferSoundT.free_case`): the local's recorded value
  type is its type, complete and not a λ type as executed frame construction
  gives (`LocalOpeningCallback.frame_localTypes_complete`), and the frame
  places the local's value in that type's designated meaning;
- **a bound variable** (`InferSoundT.bound_case`): its cell's origin, past
  recorded comparisons, is a binder (the case above) or a produced value,
  whose recorded full value type is described below the inference
  (`DerivesT.typeObs`) and means what the producer's checked type means by
  origin–observation coherence strictly below: the call drops the
  inference node, which the origins, recorded before it, do not reach. -/

universe v

variable {V : Type v} [SetTheory V] {W : World} {tr : Trace}

/-- A sort's inference, possibly in another checking scope, returns the next
universe of its level under the captures. -/
theorem DerivesT.inferSort_inv {Δ g σ e j τ n} (hn : W.node e = some (.Sort j))
    (h : DerivesT W tr Δ (.infer g σ e τ) n) :
    ∃ u, W.level j = some u ∧ τ = .sort (u.under σ).succ := by
  cases h with
  | inferSort hn' hl _ hτ _ => rw [hn] at hn'; cases hn'; exact ⟨_, hl, hτ⟩
  | ioOfFull h' _ =>
    cases h' with
    | inferSort hn' hl _ hτ _ => rw [hn] at hn'; cases hn'; exact ⟨_, hl, hτ⟩
    | _ => simp_all
  | _ => simp_all

/-- **`InferSoundT` at a sort.** -/
theorem InferSoundT.sort_case {R : Reading V} {Δ : Ctx} {θ : Valuation V} {history σ e τ ρ n j}
    (hSW : SemWorld history W R) (hn : W.node e = some (.Sort j))
    (hd : DerivesT W tr Δ (.infer .full σ e τ) n) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  obtain ⟨u, hl, rfl⟩ := hd.inferSort_inv hn
  refine ⟨.atom, ∅, .atom (by simp [CVal.IsLamType]), by simp [Trace.supp], ⟨_, .atom .sort⟩,
    fun y hy => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    rw [hSW.reads.nodes] at hn
    cases hE <;> simp_all
    exact .sort
  · cases hT with
    | atom hx =>
      rw [ValDenotes.sort_inv hx, hy.sort_inv hSW.reads hn hl]
      exact ⟨IsTy_univ _, univ_mem_univ _⟩

/-- **A matched frame's local types are complete and not λ types** when its
annotations are closed: each is the evaluation of its annotation under the
empty environment, in a complete frame of a complete world
(`DerivesS.complete`). Executed frame construction supplies the closed
annotations (`LocalOpeningCallback.frame_localTypes_complete`). -/
theorem FrameMatches.localTypes_complete {names Δ en} (hm : FrameMatches W names Δ en)
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ)
    (hcl : ∀ (i : Nat) t v, en.locals.val[i]? = some (t, v) → TermClosed W t) :
    ∀ i l, Δ.locals i = some l → ValComplete W l.ty := by
  intro i l hl
  obtain ⟨_, term, hloc, -, -, -, -, heval⟩ := hm.locals i l hl
  obtain ⟨_, hs⟩ := Derives.sized heval
  exact hs.complete hW hΔc ⟨fun j hj => absurd hj (hcl i term l.value hloc j),
    fun j _ hj _ => absurd hj (hcl i term l.value hloc j)⟩

/-- A free variable's full inference types its local by the local's type. -/
theorem DerivesT.inferFree_full_inv {Δ σ e j τ n} (hn : W.node e = some (.Free j))
    (h : DerivesT W tr Δ (.infer .full σ e τ) n) : ∃ l, Δ.locals j.val = some l ∧ τ = l.ty := by
  cases h with
  | inferFree hn' hl hv _ =>
    rw [hn] at hn'; cases hn'
    have hv' := hv.derives
    simp only [LocalCode.code] at hv'
    exact ⟨_, hl, vtype_loc_inv hv'⟩
  | _ => simp_all

/-- Every denotation of a complete code that is not a λ type is a designated
meaning containing `x` that is a type, and the code has one. -/
theorem atom_iomem {R : Reading V} {Δ θ c X x} (hR : ReadingMatches W R) (hc : ValComplete W c)
    (hX : ValDenotes W R Δ θ c X) (hty : IsTy X) (hx : x ∈ˢ X) :
    (∃ T, ViewDen W R Δ .atom θ c T) ∧ ∀ T, ViewDen W R Δ .atom θ c T → IOMem T x := by
  refine ⟨⟨_, .atom hX⟩, fun T hT => ?_⟩
  cases hT with
  | atom hY =>
    obtain rfl := ValComplete.determinate hR hc.1 hc.2 X _ hX hY
    exact ⟨hty, hx⟩

/-- **`InferSoundT` at a bound variable bound by a binder.** -/
theorem InferSoundT.bound_binder_case {R : Reading V} {Δ : Ctx} {θ : Valuation V}
    {history K σ e τ ρ n i k D S}
    (hSW : SemWorld history W R) (hn : W.node e = some (.Bound i))
    (hd : DerivesT W tr Δ (.infer .full σ e τ) n) (hc : σ.cell i.val = some (.rigidVar k D))
    (ho : OriginT W tr Δ K (.binder k D) (.rigidVar k D) S)
    (hsat : OriginSat W R Δ θ (.binder k D) (.rigidVar k D) (ρ i.val)) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  obtain ⟨_, hs⟩ := hd.derives.sized
  rw [infer_rigid_full hn hc hs]
  have hD : ValComplete W D := by cases ho with | binder _ _ h => exact h
  obtain ⟨-, X, hX, hty, hx⟩ := hsat
  obtain ⟨hex, hmem⟩ := atom_iomem hSW.reads hD hX hty hx
  refine ⟨.atom, ∅, .atom hD.2, by simp [Trace.supp], hex, fun y hy => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    rw [hSW.reads.nodes] at hn
    cases hE <;> simp_all
    exact .bvar
  · rw [hy.bound_inv hSW.reads hn]
    exact hmem T hT

/-- **`InferSoundT` at a free variable**, in a frame whose local types are
complete and not λ types. -/
theorem InferSoundT.free_case {R : Reading V} {Δ : Ctx} {θ : Valuation V} {history σ e τ ρ n j}
    (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ)
    (hΔl : ∀ i l, Δ.locals i = some l → ValComplete W l.ty) (hn : W.node e = some (.Free j))
    (hd : DerivesT W tr Δ (.infer .full σ e τ) n) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  obtain ⟨l, hl, rfl⟩ := hd.inferFree_full_inv hn
  obtain ⟨-, -, -, ⟨X, hX, hty, hx⟩, -⟩ := hFS j.val l hl
  obtain ⟨hex, hmem⟩ := atom_iomem hSW.reads (hΔl _ _ hl) hX hty hx
  refine ⟨.atom, ∅, .atom (hΔl _ _ hl).2, by simp [Trace.supp], hex, fun y hy => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    rw [hSW.reads.nodes] at hn
    cases hE <;> simp_all
    exact .fvar
  · rw [hy.free_inv hSW.reads hn]
    have hfree : θ.free Δ j.val = θ.loc l.id := by simp [Valuation.free, hl]
    rw [hfree]
    exact hmem T hT

/-- An origin past its recorded comparisons. -/
def Origin.base : Origin → Origin
  | .compared o _ => o.base
  | o => o

theorem Origin.base_ne_compared : ∀ (o o' : Origin) (D : CVal), o.base ≠ .compared o' D
  | .binder .., _, _ => by simp [Origin.base]
  | .produced .., _, _ => by simp [Origin.base]
  | .compared o _, o', D => by simpa [Origin.base] using Origin.base_ne_compared o o' D

theorem OriginT.base {K o a S} (h : OriginT W tr Δ K o a S) : ∃ S', S' ⊆ S ∧ OriginT W tr Δ K o.base a S' := by
  induction h with
  | binder hk hD hc => exact ⟨_, subset_rfl, .binder hk hD hc⟩
  | produced Sc hi he hκ hta hκK hc hb ho hS _ => exact ⟨_, subset_rfl, .produced Sc hi he hκ hta hκK hc hb ho hS⟩
  | compared _ _ ih =>
    obtain ⟨S', hS', h'⟩ := ih
    exact ⟨S', hS'.trans (Finset.subset_insert _ _), h'⟩

theorem OriginSat.base {R : Reading V} {Δ θ} : ∀ {o c x}, OriginSat W R Δ θ o c x → OriginSat W R Δ θ o.base c x
  | .binder .., _, _, h => h
  | .produced .., _, _, h => h
  | .compared o _, _, _, h => OriginSat.base (o := o) h

theorem Trace.Before.not_mem {T : Trace} {S : Finset Nat} {n : Nat} (h : T.Before S n) : n ∉ T.supp S := by
  intro hn
  obtain ⟨j, hj, hjn⟩ := Trace.mem_supp.mp hn
  have h₁ := h j hj n (Trace.mem_supp.mpr ⟨n, by simp, .refl⟩)
  have h₂ := hjn.le
  omega

theorem Trace.Before.mono {T : Trace} {S S' : Finset Nat} {n : Nat} (h : T.Before S n) (hs : S' ⊆ S) :
    T.Before S' n :=
  fun j hj => h j (hs hj)

theorem Trace.Before.dep {T : Trace} {S : Finset Nat} {n m : Nat} (h : T.Before S n) (hm : m ∈ T.deps n) :
    T.Before S m :=
  fun j hj k hk => h j hj k (Trace.supp_dep hm hk)

/-- **Recording order gives `Trace.Before`**: nodes recorded in `B` precede a
derivation recorded at node `n` of an extension `B'` from `B`, in every trace
keeping `B'`'s nodes: the extension's new nodes consume only new nodes
(`Build.Ext`). -/
theorem Build.Ext.before {B B' B'' : Build} {S : Finset Nat} {n : Nat} (hS : ∀ j ∈ S, j < B.n)
    (e : B.Ext B') (k : B'.Keeps B'') (hn : B.n ≤ n) (hn' : n < B'.n) : B''.trace.Before S n := by
  have reach : ∀ i m, B''.trace.Reach i m → B.n ≤ i → i < B'.n → B.n ≤ m := by
    intro i m h
    induction h with
    | refl => exact fun h _ => h
    | @dep i j _ hj _ ih =>
      intro hi hi'
      have hj' : j ∈ B'.trace.deps i := k.2.1 i hi' ▸ hj
      have := B''.trace.deps_lt i j hj
      exact ih (e.2 i j hi hj') (by omega)
  intro j hj m hm
  obtain ⟨i, hi, him⟩ := Trace.mem_supp.mp hm
  simp only [Finset.mem_singleton] at hi
  subst hi
  have := reach _ _ him hn hn'
  have := hS j hj
  omega

/-- **Sibling dependencies do not reach each other** in a linear trace: a
node reaching another would reach its unique consumer, their common parent,
which is above both. -/
theorem Trace.sibling_not_reach {T : Trace} (hT : T.Linear) {n m₁ m₂ : Nat} (h₁ : m₁ ∈ T.deps n)
    (h₂ : m₂ ∈ T.deps n) (hne : m₁ ≠ m₂) : ¬ T.Reach m₁ m₂ := by
  intro h
  have := (Trace.reach_consumer hT h₂ h hne).le
  have := T.deps_lt _ _ h₁
  omega

/-- **A call dropping a node decreases**: a call recording a dependency of `n`,
nodes of the parent's other roots, and nodes that dependency reaches is
strictly below, when the other roots do not reach `n`. -/
theorem dep_call_decreases {T : Trace} {n m r r₀ : Nat} {S S₁ S₂ : Finset Nat} (hm : m ∈ T.deps n)
    (hS₁ : S₁ ⊆ S) (hS₂ : T.supp S₂ ⊆ T.supp {m}) (hn : n ∉ T.supp S) :
    (supportOrder T).rel ⟨r, insert m (S₁ ∪ S₂)⟩ ⟨r₀, insert n S⟩ := by
  have hlt := T.deps_lt _ _ hm
  have reach₂ : ∀ i ∈ S₂, T.Reach m i := fun i hi => by
    obtain ⟨j, hj, hji⟩ := Trace.mem_supp.mp (hS₂ (Trace.mem_supp.mpr ⟨i, hi, .refl⟩))
    simp only [Finset.mem_singleton] at hj
    exact hj ▸ hji
  refine Prod.Lex.left _ _ (Trace.supp_lt (r := n) (fun i hi => ?_) (Trace.mem_supp.mpr ⟨n, by simp, .refl⟩) ?_)
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨n, by simp, .dep hm .refl⟩
    rcases Finset.mem_union.mp hi with hi | hi
    · exact ⟨i, by simp [hS₁ hi], .refl⟩
    · exact ⟨n, by simp, .dep hm (reach₂ i hi)⟩
  · intro h
    obtain ⟨i, hi, hin⟩ := Trace.mem_supp.mp h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have := hin.le; omega
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hn (Trace.mem_supp.mpr ⟨i, hS₁ hi, hin⟩)
    · have h₁ := hin.le; have h₂ := (reach₂ i hi).le; omega

/-- **`InferSoundT` at a bound variable**, from origin–observation coherence
strictly below. -/
theorem InferSoundT.bound_case {R : Reading V} {Δ : Ctx} {θ : Valuation V}
    {history K σ e τ ρ n Γ Sσ i}
    (hW : WorldComplete W) (hΔc : FrameComplete W Δ)
    (hcoh : ∀ o', (supportOrder tr).rel o' ⟨rankInfer, insert n Sσ⟩ → OriginCohT W R Δ tr θ o')
    (hSW : SemWorld history W R) (hFS : FrameSat W R Δ θ)
    (hEO : EnvOriginT W tr Δ K (Mentions W e) σ Γ Sσ) (hES : EnvSat W R Δ θ (Mentions W e) σ ρ Γ)
    (hn : W.node e = some (.Bound i)) (hd : DerivesT W tr Δ (.infer .full σ e τ) n)
    (hbef : tr.Before Sσ n) :
    ∃ κ Sκ, TypeObsT W tr Δ τ κ Sκ ∧ tr.supp Sκ ⊆ tr.supp {n} ∧ (∃ T, ViewDen W R Δ κ θ τ T) ∧
      ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y →
        TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e ∧ ∀ T, ViewDen W R Δ κ θ τ T → IOMem T y := by
  have hd₀ := hd
  have hwd : ∀ y, TermDen R (σ.subst θ.φ) (θ.free Δ) ρ e y → TermWD R (σ.subst θ.φ) (θ.free Δ) ρ e := by
    intro y hy
    obtain ⟨E, hE, -⟩ := hy
    refine ⟨E, hE, ?_⟩
    have hn' := hn
    rw [hSW.reads.nodes] at hn'
    cases hE <;> simp_all
    exact .bvar
  cases hd with
  | @inferBound _ _ _ _ i' a _ m _ hn' hc hv hdeps =>
    rw [hn] at hn'; cases hn'
    have hm : m ∈ tr.deps n := by simp [hdeps]
    obtain ⟨Sc, hcells, hSc⟩ := hEO
    obtain ⟨haC, hoT⟩ := hcells i.val a (.bound hn) hc
    obtain ⟨-, -, hsat⟩ := hES i.val a (.bound hn) hc
    obtain ⟨S', hS', hob⟩ := hoT.base
    have hsatb := hsat.base
    generalize hb : (Γ i.val).base = ob at hob hsatb
    cases ob with
    | binder k D =>
      cases hob with
      | binder _ _ _ => exact InferSoundT.bound_binder_case hSW hn hd₀ hc (.binder ‹_› ‹_› ‹_›) hsatb
    | produced σ₀ t ta κ Γ₀ =>
      obtain ⟨⟨T₀, hT₀⟩, hmem, -⟩ := hsatb
      obtain ⟨κτ, Sτ, hobs, hSτ⟩ := (DerivesT.typeObs hW m).2 _ _ _ hv hΔc haC.1
      have hbm : tr.Before S' m := (hbef.mono (hS'.trans (hSc i.val (.bound hn)))).dep hm
      have hlt := dep_call_decreases (r := rankOriginCoh) (r₀ := rankInfer) hm
        (hS'.trans (hSc i.val (.bound hn))) hSτ hbef.not_mem
      obtain ⟨⟨T', hT'⟩, hall⟩ := hcoh _ hlt _ _ _ _ _ _ _ _ _ _ _ _ hSW hFS hob hv hobs hSτ hbm rfl ⟨T₀, hT₀⟩
        fun T hT => (hmem T hT).1
      refine ⟨κτ, Sτ, hobs, hSτ.trans (Trace.supp_dep hm), ⟨T', hT'⟩, fun y hy => ⟨hwd y hy, fun T hT => ?_⟩⟩
      obtain ⟨hg, hmeq⟩ := hall T₀ T hT₀ hT
      rw [hy.bound_inv hSW.reads hn]
      exact ⟨hg, hmeq ▸ (hmem T₀ hT₀).2⟩
    | compared o D => exact absurd hb (Origin.base_ne_compared _ _ _)
  | _ => simp_all

end Kernel.Proof.Nbe
