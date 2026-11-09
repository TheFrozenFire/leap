import Proof.Nbe.ProvenanceProj

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The reduced-codomain cases of the Π simulation

Return-compatibility for a reduced codomain compares two runs: run A
instantiates a Π-like code at a fresh rigid variable `k` (the generic run),
run B instantiates a corresponding code at the actual argument `a` designated
for `k`. Both reduce their instantiations to Π types.

- **Instantiation** (`inst_link`): a Π closure instantiates by evaluating its
  body, giving a `sameOcc` link; a lambda's type instantiates by infer-only
  inference of its body, giving a `sameInfer` link. Cell 0 is linked by
  `rigidArg`.
- **Spines** (`elims_sim_apps`): two application spines with linked arguments,
  applied to linked functions, give linked results within the larger of the
  links plus both runs, unless run A applies the successor to a literal, whose
  result is a literal.
- **δ against δ** (`pi_tag_def`): a constant recorded with two fitting classes
  and linked spines unfolds on both sides to evaluations of one definition body;
  a native step on either side ends in a literal or a Boolean constructor,
  which is no Π.
- **K-like elimination on any major, rigid included** (`pi_tag_iotaK`): a K-like
  recursor has one rule whose constructor has no fields, so both iota steps
  apply one rule right-hand side to linked parameters, motives, minors and
  extra arguments; the major premise, and the constructor built from its type,
  do not reach the result.
- **Constructor majors** (`pi_tag_iotaCtor`): when both iota steps expose
  constructors of their majors directly, the constructor simulation links the
  constructors, both select one rule, and the fields are linked.
- **Literal majors** (`iota_lit_link`): when both majors reduce to literals,
  the literal simulation makes them one literal; both steps convert it to one
  constructor (`Nat.zero`, `Nat.succ` of a literal, or the string constructor
  of linked character lists), select one rule, and link the results.
- **Structure η on a rigid structure** (`eta_field_link`): A's η-expansion
  projects each field of its neutral major; when B's major exposes a
  constructor, each projection is linked to B's field by `projRel`.

The world premises the cases use are collected in `ReductionWF`
(`Provenance.lean`). -/

/-! ## Instantiation -/

/-- Cells of environments extended by a rigid variable and by its designated
argument: cell 0 is linked by `rigidArg` with the argument's checking
evidence, the others as before. -/
theorem push_cell_link {W : World} {Δ arg k D a B nk} {σ σ' : CEnv} {m : Nat → Prop}
    (harg : arg k D = some a) (hchk : ArgChecked W Δ D a nk) (hc : CellsLinked W Δ arg m σ σ' B) :
    ∀ i c₀ c₀', (∀ j, i = j + 1 → m j) → (σ.push (.rigidVar k D)).cell i = some c₀ →
      (σ'.push a).cell i = some c₀' → ∃ k', k' ≤ max B nk ∧ Prov W Δ arg c₀ c₀' k'
  | 0, c₀, c₀', _, h₀, h₀' => by
    simp only [CEnv.cell_push_zero, Option.some.injEq] at h₀ h₀'
    subst h₀ h₀'
    exact ⟨nk, Nat.le_max_right _ _, .rigidArg harg hchk⟩
  | i + 1, c₀, c₀', hm, h₀, h₀' => by
    simp only [CEnv.cell_push_succ] at h₀ h₀'
    obtain ⟨k', hk', hp⟩ := hc.2.2 i c₀ c₀' (hm i rfl) h₀ h₀'
    exact ⟨k', Nat.le_trans hk' (Nat.le_max_left _ _), hp⟩

/-- **Instantiation at the designated argument.** Corresponding Π-like codes
instantiated at a rigid variable in run A and at its designated argument in
run B give linked codes, within the correspondence bound and both
instantiations: a `sameOcc` link for a Π closure, a `sameInfer` link for a
lambda's type. -/
theorem inst_link {W : World} {Δ arg P P' k D a τ τ' B nk s s'} (hcorr : PiCorrB W Δ arg P P' B)
    (harg : arg k D = some a) (hchk : ArgChecked W Δ D a nk)
    (h₁ : DerivesS W Δ (.inst P (.rigidVar k D) τ) s)
    (h₂ : DerivesS W Δ (.inst P' a τ') s') : ∃ n', n' ≤ max B nk + s + s' ∧ Prov W Δ arg τ τ' n' := by
  rcases hcorr with ⟨d, σ, σ', b, rfl, rfl, hc⟩ | ⟨D₁, D₂, σ, σ', b, _, rfl, rfl, _, _, hc⟩
  · cases h₁ with
    | instPi he₁ =>
      cases h₂ with
      | instPi he₂ =>
        refine ⟨max B nk + _ + _, by omega, Prov.sameOcc_of_links (n := max B nk) (by simpa using hc.1)
          (fun i hm => ?_) (fun i c₀ c₀' hm h₀ h₀' => push_cell_link harg hchk hc i c₀ c₀'
            (fun j hj => by subst hj; exact Or.inr hm) h₀ h₀') he₁ he₂⟩
        cases i with
        | zero => simp
        | succ i => simpa using hc.2.1 i (Or.inr hm)
  · cases h₁ with
    | instLamType he₁ =>
      cases h₂ with
      | instLamType he₂ =>
        let Q : Nat → Nat → Prop := fun i k' => k' ≤ max B nk ∧ ∀ c₀ c₀', Mentions W b i →
          (σ.push (.rigidVar k D)).cell i = some c₀ → (σ'.push a).cell i = some c₀' →
          Prov W Δ arg c₀ c₀' k'
        have hQ : ∀ i, ∃ k', Q i k' := by
          intro i
          by_cases hi : ∃ c₀ c₀', Mentions W b i ∧ (σ.push (.rigidVar k D)).cell i = some c₀ ∧
              (σ'.push a).cell i = some c₀'
          · obtain ⟨c₀, c₀', hm, h₀, h₀'⟩ := hi
            obtain ⟨k', hk', hp⟩ := push_cell_link harg hchk hc i c₀ c₀'
              (fun j hj => by subst hj; exact hm) h₀ h₀'
            refine ⟨k', hk', fun c₁ c₁' _ h₁ h₁' => ?_⟩
            rw [h₀] at h₁; rw [h₀'] at h₁'; cases h₁; cases h₁'; exact hp
          · exact ⟨0, Nat.zero_le _, fun c₀ c₀' hm h₀ h₀' => absurd ⟨c₀, c₀', hm, h₀, h₀'⟩ hi⟩
        refine ⟨max B nk + _ + _, by omega, .sameInfer (sz := fun i => Classical.choose (hQ i)) (n := max B nk)
          (by simpa using hc.1) (fun i hm => ?_)
          (fun i c₀ c₀' hm h₀ h₀' => (Classical.choose_spec (hQ i)).2 c₀ c₀' hm h₀ h₀')
          (fun i => (Classical.choose_spec (hQ i)).1) he₁ he₂⟩
        cases i with
        | zero => simp
        | succ i => simpa using hc.2.1 i hm

/-- **A checked application records its argument's checking evidence**: the
full inference of the argument term, its recorded conversion with the
function's domain, and the argument's evaluation, which the instantiation
receives. -/
theorem DerivesS.app_full_checked {W : World} {Δ σ e f x τ s} (hn : W.node e = some (.App f x))
    (h : DerivesS W Δ (.infer .full σ e τ) s) :
    ∃ T P D sp, DerivesS W Δ (.whnf T P) sp ∧ IsPi P ∧ Derives W Δ (.dom P D) ∧
      ((∃ A nk sa, ArgChecked W Δ D A nk ∧ DerivesS W Δ (.inst P A τ) sa) ∨
        (PiAvoids W P ∧ ∃ sa, DerivesS W Δ (.inst P .unused τ) sa)) := by
  cases h with
  | appFullUses _ _ hw hpi hd hi hc hc' _ he hinst =>
    obtain ⟨_, hc, -⟩ := ConvEither.of_oriented hc hc'
    exact ⟨_, _, _, _, hw, hpi, hd.derives, Or.inl ⟨_, _, _, ⟨_, _, _, Or.inr ⟨_, _, _, _, he, hi, rfl⟩, hc, rfl⟩, hinst⟩⟩
  | appFullAvoids _ _ hw hpi hd _ _ _ hav hinst =>
    exact ⟨_, _, _, _, hw, hpi, hd.derives, Or.inr ⟨hav, _, hinst⟩⟩
  | _ => simp_all

/-- **A checked spine application records its argument's checking evidence**:
the argument's full value type and its recorded conversion with the domain. -/
theorem DerivesS.spine_full_checked {W : World} {Δ c T a es τ s}
    (h : DerivesS W Δ (.spine .full c T (.app a :: es) τ) s) :
    ∃ P D T' nk sa, IsPi P ∧ Derives W Δ (.whnf T P) ∧ Derives W Δ (.dom P D) ∧
      ArgChecked W Δ D a nk ∧ DerivesS W Δ (.inst P a T') sa := by
  cases h with
  | spineAppFull hw hpi hd hv hc hc' hinst _ =>
    obtain ⟨_, hc, -⟩ := ConvEither.of_oriented hc hc'
    exact ⟨_, _, _, _, _, hpi, hw.derives, hd.derives, ⟨_, _, _, Or.inl hv, hc, rfl⟩, hinst⟩

/-! ## Spines -/

/-- Two argument lists of one length, linked pointwise within `B`. -/
def ArgsLinked (W : World) (Δ : Ctx) (arg : Nat → CVal → Option CVal) (xs xs' : List CVal)
    (B : Nat) : Prop :=
  xs.length = xs'.length ∧ ∀ (j : Nat) a a', xs[j]? = some a → xs'[j]? = some a' → ∃ k, k ≤ B ∧ Prov W Δ arg a a' k

theorem ArgsLinked.take {W : World} {Δ arg xs xs' B} (h : ArgsLinked W Δ arg xs xs' B) (k : Nat) :
    ArgsLinked W Δ arg (xs.take k) (xs'.take k) B :=
  ⟨by simp [h.1], fun j a a' ha ha' => by
    rw [List.getElem?_take] at ha ha'
    split at ha <;> simp_all
    exact h.2 j a a' ha ha'⟩

theorem ArgsLinked.drop {W : World} {Δ arg xs xs' B} (h : ArgsLinked W Δ arg xs xs' B) (k : Nat) :
    ArgsLinked W Δ arg (xs.drop k) (xs'.drop k) B :=
  ⟨by simp [h.1], fun j a a' ha ha' => by
    rw [List.getElem?_drop] at ha ha'
    exact h.2 _ a a' ha ha'⟩

theorem ArgsLinked.append {W : World} {Δ arg xs xs' ys ys' B} (h : ArgsLinked W Δ arg xs xs' B)
    (h' : ArgsLinked W Δ arg ys ys' B) : ArgsLinked W Δ arg (xs ++ ys) (xs' ++ ys') B :=
  ⟨by simp [h.1, h'.1], fun j a a' ha ha' => by
    rw [List.getElem?_append] at ha ha'
    rw [← h.1] at ha'
    split at ha
    · rw [if_pos ‹_›] at ha'; exact h.2 j a a' ha ha'
    · rw [if_neg ‹_›] at ha'; exact h'.2 _ a a' ha ha'⟩

theorem appElims_of_noProj : ∀ {es : List CElim}, NoProj es → ∃ xs, es = appElims xs
  | [], _ => ⟨[], rfl⟩
  | e :: es, h => by
    obtain ⟨a, rfl⟩ := h e (List.mem_cons_self ..)
    obtain ⟨xs, rfl⟩ := appElims_of_noProj (es := es) fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨a :: xs, rfl⟩

theorem leadingArgs_appElims : ∀ xs : List CVal, leadingArgs (appElims xs) = (xs, [])
  | [] => rfl
  | x :: xs => by simp [appElims_cons, leadingArgs, leadingArgs_appElims xs]

theorem appArgs_appElims : ∀ xs : List CVal, appArgs (appElims xs) = some xs
  | [] => rfl
  | x :: xs => by simp [appElims_cons, appArgs, appArgs_appElims xs]

/-- **Linked spines**: application spines with arguments linked within `B`,
applied to linked functions, give linked results within the larger bound plus
both runs, less two; or run A applied the successor to a literal and its
result is a literal. The λ simulation is used below `M`. -/
theorem elims_sim_apps {W : World} {Δ arg M} (hlam : LamSim W Δ arg M) :
    ∀ {xs xs' : List CVal} {f f' r r' nf B s s'}, ArgsLinked W Δ arg xs xs' B →
    Prov W Δ arg f f' nf → DerivesS W Δ (.applyElims f (appElims xs) r) s →
    DerivesS W Δ (.applyElims f' (appElims xs') r') s' → max nf B + s + s' ≤ M →
    (∃ n', n' + 2 ≤ max nf B + s + s' ∧ Prov W Δ arg r r' n') ∨ ∃ k, r = .nat k
  | [], xs', f, f', r, r', nf, B, s, s', hl, hf, h₁, h₂, _ => by
    cases xs' with
    | cons => simp [ArgsLinked] at hl
    | nil =>
      cases h₁; cases h₂
      exact Or.inl ⟨nf, by omega, hf⟩
  | x :: xs, xs', f, f', r, r', nf, B, s, s', hl, hf, h₁, h₂, hM => by
    cases xs' with
    | nil => simp [ArgsLinked] at hl
    | cons x' xs' =>
      rw [appElims_cons] at h₁ h₂
      obtain ⟨k₀, hk₀, hx⟩ := hl.2 0 x x' rfl rfl
      have hl' : ArgsLinked W Δ arg xs xs' B :=
        ⟨by simpa using hl.1, fun j a a' ha ha' => hl.2 (j + 1) a a' ha ha'⟩
      cases h₁ with
      | elimsApp ha hr =>
        cases h₂ with
        | elimsApp ha' hr' =>
          have := ha.pos; have := ha'.pos; have := hr.pos; have := hr'.pos
          cases ha with
          | beta hb =>
            obtain ⟨n₁, hn₁, hlt⟩ := beta_beta hlam hf trivial (by omega) hx (.beta hb) ha'
            rcases elims_sim_apps hlam hl' hn₁ hr hr' (by omega) with ⟨n', hle, hp⟩ | hnat
            · exact Or.inl ⟨n', by omega, hp⟩
            · exact Or.inr hnat
          | succLit =>
            cases xs with
            | nil => cases hr; exact Or.inr ⟨_, rfl⟩
            | cons y ys => rw [appElims_cons] at hr; cases hr with | elimsApp hy => cases hy
          | neutralApp =>
            rcases elims_sim_apps hlam hl' (.appRel hf hx ha') hr hr' (by omega) with ⟨n', hle, hp⟩ | hnat
            · exact Or.inl ⟨n', by omega, hp⟩
            · exact Or.inr hnat

/-! ## Steps of linked constants -/

/-- A step of a constant-headed neutral needs a reducing class. -/
theorem DerivesS.step_const_class {W : World} {Δ k us c es r t}
    (h : DerivesS W Δ (.step (.neutral (.const k us c) es) r) t) :
    c = .Definition ∨ c = .Recursor ∨ c = .QuotLift ∨ c = .QuotInd := by
  cases h with
  | stepNative => exact Or.inl rfl
  | stepDelta => exact Or.inl rfl
  | stepIota => exact Or.inr (Or.inl rfl)
  | stepQuot hc => rcases hc with rfl | rfl <;> simp

/-- A native result is a literal or a Boolean constant. -/
theorem NativeResult.shape {W : World} {op x y r} (h : NativeResult W op x y r) :
    (∃ k, r = .nat k) ∨ ∃ k cl, (op = .Beq ∨ op = .Ble) ∧
      (W.Known W.known.bool_true k ∨ W.Known W.known.bool_false k) ∧
      W.ClassFits k cl ∧ r = .neutral (.const k [] cl) [] := by
  cases op <;> simp only [NativeResult] at h
  all_goals first
    | exact Or.inl ⟨_, h⟩
    | exact Or.inl ⟨_, h.2⟩
    | (rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact Or.inl ⟨_, rfl⟩)
    | (obtain ⟨k, hk, cl, hcl, rfl⟩ := h
       refine Or.inr ⟨k, cl, by simp, ?_, hcl, rfl⟩
       split at hk
       · exact Or.inl hk
       · exact Or.inr hk)

/-- **A native step reaches no Π**: its result is a literal or a Boolean
constructor, neither of which reduces. -/
theorem native_no_pi {W : World} {Δ} (hwf : ReductionWF W) {n op x y r P q}
    (ha : W.authorized n) (ho : W.natOp n = some op)
    (hr : NativeResult W op x y r) (hw : DerivesS W Δ (.whnf r P) q) (hP : IsPi P) : False := by
  rcases hr.shape with ⟨k, rfl⟩ | ⟨k, cl, hop, hk, hcl, rfl⟩
  · rw [WhnfD.of_not_neutral hw.derives (by simp [CVal.IsNeutral])] at hP
    exact hP
  · cases hw with
    | whnfRefl => exact hP
    | whnfStep hs _ =>
      have hc := hwf.boolCtor n op k ha ho hop hk
      rcases hcl with rfl | rfl
      · rcases hs.step_const_class with h | h | h | h <;> simp_all [World.cls]
      · rcases hs.step_const_class with h | h | h | h <;> cases h

/-- The class of a declared constant is the class of its declaration's kind. -/
theorem World.cls_def {W : World} {n d value hints} (hd : W.decl n = some d)
    (hk : d.kind = .Definition value hints) : W.cls n = .Definition := by
  simp [World.cls, classOf, hd, hk]

theorem World.cls_rec {W : World} {n d np ni nm nmin rules k induct} (hd : W.decl n = some d)
    (hk : d.kind = .Recursor np ni nm nmin rules k induct) : W.cls n = .Recursor := by
  simp [World.cls, classOf, hd, hk]

/-- The step of a definitional constant that reaches a Π is its δ step. -/
theorem def_step {W : World} {Δ} (hwf : ReductionWF W) {n us c es d value hints v P t q}
    (hd : W.decl n = some d) (hk : d.kind = .Definition value hints)
    (hs : DerivesS W Δ (.step (.neutral (.const n us c) es) v) t) (hw : DerivesS W Δ (.whnf v P) q)
    (hP : IsPi P) : ∃ h₀ e a, DerivesS W Δ (.eval (CEnv.root d.params us) value h₀) e ∧
      DerivesS W Δ (.applyElims h₀ es v) a ∧ t = e + a + 1 := by
  cases hs with
  | stepNative _ ho ha _ _ hr => exact (native_no_pi hwf ha ho hr hw hP).elim
  | stepDelta hd' hk' _ _ he ha =>
    rw [hd] at hd'; cases hd'
    rw [hk] at hk'; cases hk'
    exact ⟨_, _, _, he, ha, rfl⟩
  | stepIota hd' hk' => rw [hd] at hd'; cases hd'; rw [hk] at hk'; cases hk'
  | stepQuot hc hcls => rcases hc with rfl | rfl <;> simp [World.ClassIs, World.cls_def hd hk] at hcls

/-- Linked tag spines without projections are application spines with linked
arguments. -/
theorem tag_args {W : World} {Δ arg es es' m} {sz : Nat → Nat} (hnp : NoProj es)
    (hlen : es.length = es'.length)
    (hshape : ∀ (j : Nat) (e e' : CElim), es[j]? = some e → es'[j]? = some e' →
      (∃ p q, e = .proj p q ∧ e' = .proj p q) ∨ ∃ a a', e = .app a ∧ e' = .app a')
    (hargs : ∀ (j : Nat) (a a' : CVal), es[j]? = some (.app a) → es'[j]? = some (.app a') →
      Prov W Δ arg a a' (sz j)) (hsz : ∀ j, sz j ≤ m) :
    ∃ xs xs', es = appElims xs ∧ es' = appElims xs' ∧ ArgsLinked W Δ arg xs xs' m := by
  obtain ⟨xs, rfl⟩ := appElims_of_noProj hnp
  have hnp' : NoProj es' := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨e₀, he₀⟩ : ∃ e₀, (appElims xs)[j]? = some e₀ :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hj)⟩
    rcases hshape j e₀ _ he₀ (List.getElem?_eq_getElem hj) with ⟨_, _, rfl, -⟩ | ⟨_, a', _, he'⟩
    · rw [appElims_getElem?] at he₀; simp at he₀
    · exact ⟨a', he'⟩
  obtain ⟨xs', rfl⟩ := appElims_of_noProj hnp'
  refine ⟨xs, xs', rfl, rfl, by simpa [appElims] using hlen, fun j a a' ha ha' => ⟨sz j, hsz j, ?_⟩⟩
  exact hargs j a a' (by rw [appElims_getElem?, ha]; rfl) (by rw [appElims_getElem?, ha']; rfl)

/-- Two evaluations of one definition body under the same root environment. -/
theorem root_link {W : World} {Δ arg ps us e h₀ h₀' s s'}
    (h₁ : DerivesS W Δ (.eval (CEnv.root ps us) e h₀) s)
    (h₂ : DerivesS W Δ (.eval (CEnv.root ps us) e h₀') s') : Prov W Δ arg h₀ h₀' (s + s') := by
  have := Prov.sameOcc_of_links (arg := arg) (n := 0) rfl (fun _ _ => Iff.rfl)
    (fun i c₀ c₀' _ hc _ => by simp [CEnv.root, CEnv.cell, CEnv.cells] at hc) h₁ h₂
  simpa using this

/-- **δ against δ.** A definitional constant recorded with two fitting classes
and linked application spines (`tag`), reduced to Π types by both runs: both
runs unfold it (a native step reaches no Π), and the unfoldings are linked; the
Π simulation is called on the remaining runs below the parent measure. -/
theorem pi_tag_def {W : World} {Δ arg cert} (hwf : ReductionWF W) {n us c c' es es' m d value hints P P' s s'}
    {sz : Nat → Nat} (hd : W.decl n = some d) (hk : d.kind = .Definition value hints)
    (hnp : NoProj es) (hlen : es.length = es'.length)
    (hshape : ∀ (j : Nat) (e e' : CElim), es[j]? = some e → es'[j]? = some e' →
      (∃ p q, e = .proj p q ∧ e' = .proj p q) ∨ ∃ a a', e = .app a ∧ e' = .app a')
    (hargs : ∀ (j : Nat) (a a' : CVal), es[j]? = some (.app a) → es'[j]? = some (.app a') →
      Prov W Δ arg a a' (sz j)) (hsz : ∀ j, sz j ≤ m)
    (hpi : PiSim W Δ arg cert (m + s + s')) (hlam : LamSim W Δ arg (m + s + s'))
    (hA : DerivesS W Δ (.whnf (.neutral (.const n us c) es) P) s)
    (hB : DerivesS W Δ (.whnf (.neutral (.const n us c') es') P') s') (hP : IsPi P) (hP' : IsPi P') :
    PiJoinB W Δ arg cert P P' (m + s + s') := by
  obtain ⟨xs, xs', rfl, rfl, hl⟩ := tag_args hnp hlen hshape hargs hsz
  cases hA with
  | whnfRefl => exact hP.elim
  | whnfStep hs hq =>
    cases hB with
    | whnfRefl => exact hP'.elim
    | whnfStep hs' hq' =>
      obtain ⟨h₀, e, a, he, ha, rfl⟩ := def_step hwf hd hk hs hq hP
      obtain ⟨h₀', e', a', he', ha', rfl⟩ := def_step hwf hd hk hs' hq' hP'
      have := hq.pos; have := hq'.pos
      rcases elims_sim_apps hlam hl (root_link (arg := arg) he he') ha ha' (by omega) with
        ⟨n', hle, hp⟩ | ⟨k, rfl⟩
      · exact (hpi _ _ _ _ _ _ _ hp hq hq' hP hP' (by omega)).mono (by omega)
      · rw [WhnfD.of_not_neutral hq.derives (by simp [CVal.IsNeutral])] at hP
        exact hP.elim

/-- A one-rule list finds its rule for any constructor it finds one for. -/
theorem find?_singleton {rule rule' : env.Rule} {c : Std.U32}
    (h : [rule].find? (·.ctor = c) = some rule') : rule' = rule := by
  simp only [List.find?_cons, List.find?_nil] at h
  split at h <;> simp_all

/-- **The K-like iota step**: with a single rule whose constructor has no
fields, the step applies the rule's right-hand side to the parameters, motives,
minors and extra arguments; the major premise and the constructor built from
its type do not reach the result. -/
theorem rec_step_k {W : World} {Δ n us c xs d np ni nm nmin rules induct rule v t}
    (hd : W.decl n = some d) (hk : d.kind = .Recursor np ni nm nmin rules true induct)
    (hrule : rules.val = [rule]) (hnf : rule.nfields.val = 0)
    (hs : DerivesS W Δ (.step (.neutral (.const n us c) (appElims xs)) v) t) :
    ∃ rhs e a, DerivesS W Δ (.eval (CEnv.root d.params us) rule.rhs rhs) e ∧
      DerivesS W Δ (.applyElims rhs (appElims (xs.take (np.val + nm.val + nmin.val) ++
        xs.drop (np.val + nm.val + nmin.val + ni.val + 1))) v) a ∧ e + a < t := by
  generalize hes : appElims xs = es at hs
  cases hs with
  | stepNative hc => simp [World.ClassIs, World.cls_rec hd hk] at hc
  | stepDelta hd' hk' => rw [hd] at hd'; cases hd'; rw [hk] at hk'; cases hk'
  | stepIota hd' hk' _ _ _ _ _ _ _ hfind _ _ _ _ _ h15 h16 h17 =>
    subst hes
    rw [hd] at hd'; cases hd'
    rw [hk] at hk'; cases hk'
    rw [hrule] at hfind
    cases find?_singleton hfind
    simp only [leadingArgs_appElims, hnf, Nat.sub_zero, List.drop_length, List.append_nil] at h16 h17
    cases h17
    exact ⟨_, _, _, h15, h16, by omega⟩
  | stepQuot hc hcls =>
    rcases hc with rfl | rfl <;> simp [World.ClassIs, World.cls_rec hd hk] at hcls

/-- **K-like elimination on any major, rigid included.** A K-like recursor
recorded with two fitting classes and linked application spines, reduced to Π
types by both runs: both iota steps apply the one rule's right-hand side,
evaluated under one root environment, to linked arguments; the Π simulation is
called on the remaining runs below the parent measure. -/
theorem pi_tag_iotaK {W : World} {Δ arg cert} (hwf : ReductionWF W)
    {n us c c' es es' m d np ni nm nmin rules induct P P' s s'} {sz : Nat → Nat}
    (hd : W.decl n = some d) (hk : d.kind = .Recursor np ni nm nmin rules true induct)
    (hnp : NoProj es) (hlen : es.length = es'.length)
    (hshape : ∀ (j : Nat) (e e' : CElim), es[j]? = some e → es'[j]? = some e' →
      (∃ p q, e = .proj p q ∧ e' = .proj p q) ∨ ∃ a a', e = .app a ∧ e' = .app a')
    (hargs : ∀ (j : Nat) (a a' : CVal), es[j]? = some (.app a) → es'[j]? = some (.app a') →
      Prov W Δ arg a a' (sz j)) (hsz : ∀ j, sz j ≤ m)
    (hpi : PiSim W Δ arg cert (m + s + s')) (hlam : LamSim W Δ arg (m + s + s'))
    (hA : DerivesS W Δ (.whnf (.neutral (.const n us c) es) P) s)
    (hB : DerivesS W Δ (.whnf (.neutral (.const n us c') es') P') s') (hP : IsPi P) (hP' : IsPi P') :
    PiJoinB W Δ arg cert P P' (m + s + s') := by
  obtain ⟨xs, xs', rfl, rfl, hl⟩ := tag_args hnp hlen hshape hargs hsz
  obtain ⟨rule, hrule, hnf⟩ := hwf.kLike _ _ _ _ _ _ _ _ hd hk
  have hl' := (hl.take (np.val + nm.val + nmin.val)).append (hl.drop (np.val + nm.val + nmin.val + ni.val + 1))
  cases hA with
  | whnfRefl => exact hP.elim
  | whnfStep hs hq =>
    cases hB with
    | whnfRefl => exact hP'.elim
    | whnfStep hs' hq' =>
      obtain ⟨rhs, e, a, he, ha, hlt⟩ := rec_step_k hd hk hrule hnf hs
      obtain ⟨rhs', e', a', he', ha', hlt'⟩ := rec_step_k hd hk hrule hnf hs'
      have := hq.pos; have := hq'.pos
      rcases elims_sim_apps hlam hl' (root_link (arg := arg) he he') ha ha' (by omega) with
        ⟨n', hle, hp⟩ | ⟨k, rfl⟩
      · exact (hpi _ _ _ _ _ _ _ hp hq hq' hP hP' (by omega)).mono (by omega)
      · rw [WhnfD.of_not_neutral hq.derives (by simp [CVal.IsNeutral])] at hP
        exact hP.elim

theorem ArgsLinked.mono {W : World} {Δ arg xs xs' B B'} (h : ArgsLinked W Δ arg xs xs' B) (hB : B ≤ B') :
    ArgsLinked W Δ arg xs xs' B' :=
  ⟨h.1, fun j a a' ha ha' => (h.2 j a a' ha ha').imp fun _ hk => ⟨Nat.le_trans hk.1 hB, hk.2⟩⟩

theorem appArgs_eq : ∀ {ces : List CElim} {cargs : List CVal}, appArgs ces = some cargs →
    ces = appElims cargs
  | [], _, h => by simp [appArgs] at h; subst h; rfl
  | .app a :: ces, cargs, h => by
    simp only [appArgs, Option.map_eq_some_iff] at h
    obtain ⟨cs, hc, rfl⟩ := h
    rw [appArgs_eq hc]; rfl
  | .proj .. :: _, _, h => by simp [appArgs] at h

/-- A constructor correspondence links the constructors' argument lists. -/
theorem CtorCorrB.args {W : World} {Δ arg c cus ces c' cus' ces' cargs cargs' B}
    (h : CtorCorrB W Δ arg (.neutral (.const c cus .Constructor) ces)
      (.neutral (.const c' cus' .Constructor) ces') B)
    (hc : appArgs ces = some cargs) (hc' : appArgs ces' = some cargs') :
    c = c' ∧ ArgsLinked W Δ arg cargs cargs' B := by
  obtain ⟨_, _, _, _, _, he₁, he₂, hlen, hshape⟩ := h
  cases he₁; cases he₂
  rw [appArgs_eq hc] at hlen hshape
  rw [appArgs_eq hc'] at hlen hshape
  refine ⟨rfl, by simpa [appElims] using hlen, fun j a a' ha ha' => ?_⟩
  rcases hshape j (.app a) (.app a') (by rw [appElims_getElem?, ha]; rfl)
      (by rw [appElims_getElem?, ha']; rfl) with ⟨_, _, he, _⟩ | ⟨_, _, he, he', hk⟩
  · cases he
  · cases he; cases he'; exact hk

/-- **Iota on constructor majors.** Two iota steps of one recursor with linked
argument lists, whose majors reduce directly to constructors (no η-expansion,
no literal conversion): the constructor simulation, below `M`, links the
constructors; both steps select one rule and apply its right-hand side,
evaluated under one root environment, to linked arguments. The results are
linked within the larger of the rule evaluations and the argument and
constructor bounds, plus both applications, less two; or run A's result is a
literal. -/
theorem iota_ctor_link {W : World} {Δ arg M} (hctor : CtorSim W Δ arg M) (hlam : LamSim W Δ arg M)
    {xs xs' : List CVal} {m idx pre post : Nat} {ps : List ConLeche.Name} {us : List Lvl}
    {rules : List env.Rule} {m0 m0' c cus ces c' cus' ces' cargs cargs' rule rule' rhs rhs' r r'}
    {s3 s3' s6 s6' s7 s7'} (hl : ArgsLinked W Δ arg xs xs' m)
    (hm0 : xs[idx]? = some m0) (hm0' : xs'[idx]? = some m0')
    (h3 : DerivesS W Δ (.whnf m0 (.neutral (.const c cus .Constructor) ces)) s3)
    (h3' : DerivesS W Δ (.whnf m0' (.neutral (.const c' cus' .Constructor) ces')) s3')
    (hc : appArgs ces = some cargs) (hc' : appArgs ces' = some cargs')
    (hr : rules.find? (·.ctor = c) = some rule) (hr' : rules.find? (·.ctor = c') = some rule')
    (h6 : DerivesS W Δ (.eval (CEnv.root ps us) rule.rhs rhs) s6)
    (h6' : DerivesS W Δ (.eval (CEnv.root ps us) rule'.rhs rhs') s6')
    (h7 : DerivesS W Δ (.applyElims rhs (appElims (xs.take pre ++
      cargs.drop (cargs.length - rule.nfields.val) ++ xs.drop post)) r) s7)
    (h7' : DerivesS W Δ (.applyElims rhs' (appElims (xs'.take pre ++
      cargs'.drop (cargs'.length - rule'.nfields.val) ++ xs'.drop post)) r') s7')
    (hM : m + s3 + s3' + s6 + s6' + s7 + s7' < M) :
    (∃ n', n' + 2 ≤ max (s6 + s6') (m + s3 + s3') + s7 + s7' ∧ Prov W Δ arg r r' n') ∨
      ∃ k, r = .nat k := by
  obtain ⟨k₀, hk₀, hlink⟩ := hl.2 idx m0 m0' hm0 hm0'
  obtain ⟨rfl, hargs⟩ := (hctor _ _ _ _ _ _ _ hlink h3 h3' trivial trivial (by omega)).args hc hc'
  rw [hr] at hr'; cases hr'
  have hB : max m (k₀ + s3 + s3') ≤ m + s3 + s3' := by omega
  have hall := (((hl.take pre).mono (Nat.le_max_left _ (k₀ + s3 + s3'))).append
    ((hargs.drop (cargs.length - rule.nfields.val)).mono (Nat.le_max_right m _))).append
    ((hl.drop post).mono (Nat.le_max_left _ (k₀ + s3 + s3')))
  rw [← hargs.1] at h7'
  rcases elims_sim_apps hlam hall (root_link (arg := arg) h6 h6') h7 h7' (by omega) with
    ⟨n', hle, hp⟩ | hnat
  · exact Or.inl ⟨n', by omega, hp⟩
  · exact Or.inr hnat

theorem ArgsLinked.refl {W : World} {Δ arg} (xs : List CVal) (B : Nat)
    (hf : ∀ x ∈ xs, DesigFresh arg x) : ArgsLinked W Δ arg xs xs B :=
  ⟨rfl, fun j a a' ha ha' => by
    have := hf a (List.mem_of_getElem? ha)
    rw [ha] at ha'; cases ha'; exact ⟨0, Nat.zero_le _, .refl this⟩⟩

/-- A literal major converted to a constructor: the constructor and its
arguments. The supplied constructor exposures of two expansions are compared
below their consumed evidence. No class is imposed on the expansion head. -/
theorem iotaLit_link {W : World} {Δ arg M} (hwf : ReductionWF W)
    (hctor : CtorSim W Δ arg M) {l c cus ces c' cus' ces' cargs cargs' s s'}
    (hL : IsLit l) (h : DerivesS W Δ (.iotaLit l (.neutral (.const c cus .Constructor) ces)) s)
    (h' : DerivesS W Δ (.iotaLit l (.neutral (.const c' cus' .Constructor) ces')) s')
    (hc : appArgs ces = some cargs) (hc' : appArgs ces' = some cargs')
    (hM : s + s' < M) :
    ∃ k, k < s + s' ∧ c = c' ∧ ArgsLinked W Δ arg cargs cargs' k := by
  have := h.pos; have := h'.pos
  cases l with
  | nat k =>
    cases h with
    | litNat hn =>
      cases h' with
      | litNat hn' =>
        cases k with
        | zero =>
          obtain ⟨z, hz, cl, -, he⟩ := hn
          obtain ⟨z', hz', cl', -, he'⟩ := hn'
          cases he; cases he'
          cases hz.unique hz'
          simp [appArgs] at hc hc'
          subst hc hc'
          exact ⟨0, by omega, rfl, ArgsLinked.refl _ _ (fun x hx => by simp at hx)⟩
        | succ k =>
          obtain ⟨sc, cl, hs, -, he⟩ := hn
          obtain ⟨sc', cl', hs', -, he'⟩ := hn'
          cases he; cases he'
          cases hs.unique hs'
          simp [appArgs] at hc hc'
          subst hc hc'
          exact ⟨0, by omega, rfl, ArgsLinked.refl _ _ (fun x hx => by
            simp at hx; subst hx; exact fun _ _ _ _ => by simp [CVal.Fresh])⟩
  | str e =>
    cases h with
    | litStr hs hw =>
      cases h' with
      | litStr hs' hw' =>
        have hlink := strCtor_link (arg := arg) hwf hs hs'
        have corr := hctor _ _ _ _ _ _ _ hlink hw hw' trivial trivial (by omega)
        exact ⟨_, by omega, corr.args hc hc'⟩
  | _ => exact hL.elim

/-- **Iota on literal majors.** Two iota steps of one recursor with linked
argument lists, whose majors reduce directly to literals: the literal
simulation, below `M`, makes them one literal; both steps convert it to one
constructor with linked arguments using their supplied exposure runs, select one rule and apply
its right-hand side, evaluated under one root environment, to linked
arguments. The results are linked within the larger of the rule evaluations
and the argument bound, plus both applications, less two; or run A's result is
a literal. -/
theorem iota_lit_link {W : World} {Δ arg M} (hwf : ReductionWF W) (hlit : LitSim W Δ arg M)
    (hlam : LamSim W Δ arg M) (hctor : CtorSim W Δ arg M)
    {xs xs' : List CVal} {m idx pre post : Nat} {ps : List ConLeche.Name} {us : List Lvl}
    {rules : List env.Rule} {m0 m0' l l' c cus ces c' cus' ces' cargs cargs' rule rule' rhs rhs' r r'}
    {s3 s3' s4 s4' s6 s6' s7 s7'} (hl : ArgsLinked W Δ arg xs xs' m)
    (hm0 : xs[idx]? = some m0) (hm0' : xs'[idx]? = some m0')
    (h3 : DerivesS W Δ (.whnf m0 l) s3) (h3' : DerivesS W Δ (.whnf m0' l') s3')
    (hL : IsLit l) (hL' : IsLit l')
    (h4 : DerivesS W Δ (.iotaLit l (.neutral (.const c cus .Constructor) ces)) s4)
    (h4' : DerivesS W Δ (.iotaLit l' (.neutral (.const c' cus' .Constructor) ces')) s4')
    (hc : appArgs ces = some cargs) (hc' : appArgs ces' = some cargs')
    (hr : rules.find? (·.ctor = c) = some rule) (hr' : rules.find? (·.ctor = c') = some rule')
    (h6 : DerivesS W Δ (.eval (CEnv.root ps us) rule.rhs rhs) s6)
    (h6' : DerivesS W Δ (.eval (CEnv.root ps us) rule'.rhs rhs') s6')
    (h7 : DerivesS W Δ (.applyElims rhs (appElims (xs.take pre ++
      cargs.drop (cargs.length - rule.nfields.val) ++ xs.drop post)) r) s7)
    (h7' : DerivesS W Δ (.applyElims rhs' (appElims (xs'.take pre ++
      cargs'.drop (cargs'.length - rule'.nfields.val) ++ xs'.drop post)) r') s7')
    (hM : m + s3 + s3' + s4 + s4' + s6 + s6' + s7 + s7' < M) :
    (∃ n', n' + 2 ≤ max (s6 + s6') (m + s4 + s4') + s7 + s7' ∧ Prov W Δ arg r r' n') ∨ ∃ k, r = .nat k := by
  obtain ⟨k₀, hk₀, hlink⟩ := hl.2 idx m0 m0' hm0 hm0'
  cases hlit _ _ _ _ _ _ _ hlink h3 h3' hL hL' (by omega)
  obtain ⟨k, hk, rfl, hargs⟩ := iotaLit_link (arg := arg) hwf hctor hL h4 h4' hc hc' (by omega)
  rw [hr] at hr'; cases hr'
  rw [← hargs.1] at h7'
  have hall := (((hl.take pre).mono (Nat.le_max_left m k)).append
    ((hargs.drop (cargs.length - rule.nfields.val)).mono (Nat.le_max_right m k))).append
      ((hl.drop post).mono (Nat.le_max_left m k))
  rcases elims_sim_apps hlam hall (root_link (arg := arg) h6 h6') h7 h7' (by omega) with
    ⟨n', hle, hp⟩ | hnat
  · exact Or.inl ⟨n', by omega, hp⟩
  · exact Or.inr hnat

end Kernel.Proof.Nbe
