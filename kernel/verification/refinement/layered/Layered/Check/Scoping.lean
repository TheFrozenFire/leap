import Layered.Check.Independent
import Layered.Check.Strengthen

/-!
# Scoping of Raw Terms

A raw term is closed when it mentions no free local. Closing a local removes it; binding a list of
locals leaves the locals of a binder's domain outside the binders before it, and the locals of the body
outside all binders.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem freeBound_eq_zero_iff {t : RawTerm} : t.freeBound = 0 ↔ ∀ i, ¬ FreeIn i t := by
  constructor
  · intro h i hi
    have := freeIn_lt hi
    omega
  · intro h
    induction t with
    | free v => exact absurd rfl (h v)
    | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      simp only [RawTerm.freeBound]
      rw [ihf (fun i hi => h i (.inl hi)), iha (fun i hi => h i (.inr hi))]
      rfl
    | letE t v b iht ihv ihb =>
      simp only [RawTerm.freeBound]
      rw [iht (fun i hi => h i (.inl hi)), ihv (fun i hi => h i (.inr (.inl hi))),
        ihb (fun i hi => h i (.inr (.inr hi)))]
      rfl
    | proj n k s ihs =>
      simp only [RawTerm.freeBound]
      exact ihs (fun i hi => h i hi)
    | _ => rfl

theorem freeIn_close {i v : U32} : ∀ {t : RawTerm} {d : Nat}, FreeIn i (t.close v d) → FreeIn i t ∧ i ≠ v
  | .free w, d, h => by
    simp only [RawTerm.close] at h
    split at h
    · exact absurd h (by simp [FreeIn])
    · rename_i hw
      simp only [FreeIn] at h
      subst h
      exact ⟨rfl, hw⟩
  | .app f a, d, h | .lam f a, d, h | .pi f a, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr h1, h2⟩
  | .letE t x b, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    rcases h with h | h | h
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr (.inl h1), h2⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h; exact ⟨.inr (.inr h1), h2⟩
  | .proj n k s, d, h => by
    simp only [RawTerm.close, FreeIn] at h
    obtain ⟨h1, h2⟩ := freeIn_close h
    exact ⟨h1, h2⟩
  | .bound _, _, h | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h => by
    simp [RawTerm.close, FreeIn] at h

theorem freeIn_binderRaw {i : U32} {lam : Bool} {T b : RawTerm} (h : FreeIn i (binderRaw lam T b)) :
    FreeIn i T ∨ FreeIn i b := by
  cases lam <;> simpa [binderRaw, FreeIn] using h

/-- A free local of a bound term is in a binder's domain and none of the binders before it, or in the
body and none of the binders. -/
theorem freeIn_bindRaw {i : U32} {lam : Bool} :
    ∀ {xs : List (U32 × RawTerm)} {b : RawTerm}, FreeIn i (bindRaw lam xs b) →
      (∃ (k : Nat) (hk : k < xs.length), FreeIn i (xs[k]'hk).2 ∧ ∀ (j : Nat) (hj : j < k), (xs[j]'(by omega)).1 ≠ i) ∨
      (FreeIn i b ∧ ∀ p ∈ xs, p.1 ≠ i)
  | [], b, h => .inr ⟨h, by simp⟩
  | p :: ps, b, h => by
    simp only [bindRaw, List.foldr_cons] at h
    rcases freeIn_binderRaw h with h | h
    · exact .inl ⟨0, by simp, h, fun j hj => absurd hj (by omega)⟩
    · obtain ⟨h1, h2⟩ := freeIn_close h
      rcases freeIn_bindRaw (xs := ps) h1 with ⟨k, hk, hf, hb⟩ | ⟨hf, hb⟩
      · refine .inl ⟨k + 1, by simp; omega, by simpa using hf, fun j hj => ?_⟩
        cases j with
        | zero => exact fun e => h2 e.symm
        | succ j => simpa using hb j (by omega)
      · refine .inr ⟨hf, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact fun e => h2 e.symm
        · exact hb q hq

#print axioms freeIn_bindRaw
#print axioms freeBound_eq_zero_iff

/-! ### Free locals of a term DAG and of its raw term -/

section
variable {node : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}

theorem cTermFrees_of_freeIn (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → ∀ {i : U32}, FreeIn i raw → CTermFrees node e i.val := by
  intro e raw hr
  induction hr with
  | free h => intro i hi; simp only [FreeIn] at hi; subst hi; exact .free (by rw [hn]; exact h)
  | app h _ _ ihf iha =>
    intro i hi
    rcases hi with hi | hi
    · exact .appL (by rw [hn]; exact h) (ihf hi)
    · exact .appR (by rw [hn]; exact h) (iha hi)
  | lam h _ _ iht ihb =>
    intro i hi
    rcases hi with hi | hi
    · exact .lamDom (by rw [hn]; exact h) (iht hi)
    · exact .lamBody (by rw [hn]; exact h) (ihb hi)
  | pi h _ _ iht ihb =>
    intro i hi
    rcases hi with hi | hi
    · exact .piDom (by rw [hn]; exact h) (iht hi)
    · exact .piBody (by rw [hn]; exact h) (ihb hi)
  | letE h _ _ _ iht ihv ihb =>
    intro i hi
    rcases hi with hi | hi | hi
    · exact .letTy (by rw [hn]; exact h) (iht hi)
    · exact .letVal (by rw [hn]; exact h) (ihv hi)
    · exact .letBody (by rw [hn]; exact h) (ihb hi)
  | proj h _ ihs => intro i hi; exact .projRecv (by rw [hn]; exact h) (ihs hi)
  | _ => intro i hi; simp [FreeIn] at hi

theorem freeIn_of_cTermFrees (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {i : Nat}, CTermFrees node e i → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      ∃ v : U32, v.val = i ∧ FreeIn v raw := by
  intro e i h
  induction h with
  | free h0 =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all
    exact ⟨_, rfl, rfl⟩
  | projRecv h0 _ ih =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all
    rename_i rs hs
    obtain ⟨v, hv, hf⟩ := ih (by assumption)
    exact ⟨v, hv, hf⟩
  | appL h0 _ ih | appR h0 _ ih | lamDom h0 _ ih | lamBody h0 _ ih | piDom h0 _ ih | piBody h0 _ ih
  | letTy h0 _ ih | letVal h0 _ ih | letBody h0 _ ih =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all
    obtain ⟨v, hv, hf⟩ := ih (by assumption)
    exact ⟨v, hv, by simp [FreeIn, hf]⟩

/-- A term is closed exactly when its DAG reaches no free variable. -/
theorem freeBound_zero_iff_noFrees (hn : ∀ e, node e = nodes e.val) {e : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes e raw) : raw.freeBound = 0 ↔ ∀ i, ¬ CTermFrees node e i := by
  rw [freeBound_eq_zero_iff]
  constructor
  · intro h i hi
    obtain ⟨v, -, hv⟩ := freeIn_of_cTermFrees hn hi hr
    exact h v hv
  · intro h i hi
    exact h _ (cTermFrees_of_freeIn hn hr hi)

end

#print axioms freeBound_zero_iff_noFrees

/-! ### Term DAG facts over a larger node arena -/

section
variable {node node' : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}

theorem node_old (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val)
    {e : U32} {raw : RawTerm} {X : expr_ast.Node} (hr : RawTermDenotes nodes e raw) (h0 : node' e = some X) :
    nodes e.val = some X := by
  obtain ⟨n, hc⟩ : ∃ n, nodes e.val = some n := by cases hr <;> exact ⟨_, ‹_›⟩
  have := hx e n (by rw [hn]; exact hc)
  rw [h0] at this
  cases this
  exact hc

theorem cTermFrees_back (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {i : Nat}, CTermFrees node' e i → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      CTermFrees node e i := by
  intro e i h
  induction h with
  | free h0 => intro raw hr; exact .free (by rw [hn]; exact node_old hx hn hr h0)
  | projRecv h0 _ ih =>
    intro raw hr
    have hc := node_old hx hn hr h0
    obtain ⟨rx, -, hrx⟩ := raw_inv hc hr
    exact .projRecv (by rw [hn]; exact hc) (ih hrx)
  | appL h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appL (by rw [hn]; exact hc) (ih hrx)
  | appR h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appR (by rw [hn]; exact hc) (ih hry)
  | lamDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamDom (by rw [hn]; exact hc) (ih hrx)
  | lamBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamBody (by rw [hn]; exact hc) (ih hry)
  | piDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piDom (by rw [hn]; exact hc) (ih hrx)
  | piBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piBody (by rw [hn]; exact hc) (ih hry)
  | letTy h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letTy (by rw [hn]; exact hc) (ih hrx)
  | letVal h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letVal (by rw [hn]; exact hc) (ih hry)
  | letBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letBody (by rw [hn]; exact hc) (ih hrz)

theorem cTermNames_back (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {c : U32}, CTermNames node' e c → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      CTermNames node e c := by
  intro e c h
  induction h with
  | const h0 => intro raw hr; exact .const (by rw [hn]; exact node_old hx hn hr h0)
  | projOwner h0 => intro raw hr; exact .projOwner (by rw [hn]; exact node_old hx hn hr h0)
  | projRecv h0 _ ih =>
    intro raw hr
    have hc := node_old hx hn hr h0
    obtain ⟨rx, -, hrx⟩ := raw_inv hc hr
    exact .projRecv (by rw [hn]; exact hc) (ih hrx)
  | appL h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appL (by rw [hn]; exact hc) (ih hrx)
  | appR h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appR (by rw [hn]; exact hc) (ih hry)
  | lamDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamDom (by rw [hn]; exact hc) (ih hrx)
  | lamBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamBody (by rw [hn]; exact hc) (ih hry)
  | piDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piDom (by rw [hn]; exact hc) (ih hrx)
  | piBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piBody (by rw [hn]; exact hc) (ih hry)
  | letTy h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letTy (by rw [hn]; exact hc) (ih hrx)
  | letVal h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letVal (by rw [hn]; exact hc) (ih hry)
  | letBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letBody (by rw [hn]; exact hc) (ih hrz)

theorem cTermHasStr_back (hx : ∀ e n, node e = some n → node' e = some n) (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32}, CTermHasStr node' e  → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      CTermHasStr node e  := by
  intro e h
  induction h with
  | str h0 => intro raw hr; exact .str (by rw [hn]; exact node_old hx hn hr h0)
  | projRecv h0 _ ih =>
    intro raw hr
    have hc := node_old hx hn hr h0
    obtain ⟨rx, -, hrx⟩ := raw_inv hc hr
    exact .projRecv (by rw [hn]; exact hc) (ih hrx)
  | appL h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appL (by rw [hn]; exact hc) (ih hrx)
  | appR h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .appR (by rw [hn]; exact hc) (ih hry)
  | lamDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamDom (by rw [hn]; exact hc) (ih hrx)
  | lamBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .lamBody (by rw [hn]; exact hc) (ih hry)
  | piDom h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piDom (by rw [hn]; exact hc) (ih hrx)
  | piBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, -, hrx, hry⟩ := raw_inv hc hr
    exact .piBody (by rw [hn]; exact hc) (ih hry)
  | letTy h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letTy (by rw [hn]; exact hc) (ih hrx)
  | letVal h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letVal (by rw [hn]; exact hc) (ih hry)
  | letBody h0 _ ih =>
    intro raw hr; have hc := node_old hx hn hr h0; obtain ⟨rx, ry, rz, -, hrx, hry, hrz⟩ := raw_inv hc hr
    exact .letBody (by rw [hn]; exact hc) (ih hrz)

/-- A clean term stays clean over a larger node arena in which it still decodes. -/
theorem CleanTerm.mono_nodes {W W' : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {e : U32} {raw : RawTerm}
    (h : CleanTerm W S_new F_ok e) (hx : ∀ e n, W.node e = some n → W'.node e = some n)
    (hn : ∀ e, W.node e = nodes e.val) (hr : RawTermDenotes nodes e raw) (hknown : W'.known = W.known) :
    CleanTerm W' S_new F_ok e := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc => h1 c (cTermNames_back hx hn hc hr), fun i hi => h2 i (cTermFrees_back hx hn hi hr),
    fun hs => ?_⟩
  have := h3 (cTermHasStr_back hx hn hs hr)
  unfold StringKnownClean at this ⊢
  rw [hknown]
  exact this

end

#print axioms CleanTerm.mono_nodes

/-! ### Cleanliness without new names -/

theorem stringKnownClean_none (W : World) : StringKnownClean W (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem knownClean_none (W : World) : KnownClean W (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Without new names, a term is clean when its free variables are allowed. -/
theorem cleanTerm_none_iff {W : World} {F_ok : Nat → Prop} {e : U32} :
    CleanTerm W (fun _ => false) F_ok e ↔ ∀ i, CTermFrees W.node e i → F_ok i :=
  ⟨fun h => h.2.1, fun h => ⟨fun _ _ => rfl, h, fun _ => stringKnownClean_none W⟩⟩

theorem noFrees_of_closed {en : nbe.Engine} {e : U32} (hc : TermClosed en.t e) :
    ∀ i, ¬ CTermFrees (engineWorld en).node e i := by
  obtain ⟨raw, hr, h0⟩ := hc
  exact (freeBound_zero_iff_noFrees (fun _ => rfl) hr).mp h0

/-- The world of an engine whose rows are closed is closed under its own rows without new names. -/
theorem worldSubClosed_engine {en : nbe.Engine} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK en.t en.env ctx rows) : WorldSubClosed (engineWorld en) (engineWorld en) (fun _ => false) where
  node_eq := rfl
  srcLevel_eq := rfl
  level_eq := rfl
  known_eq := rfl
  natOp_eq := rfl
  authorized_eq := rfl
  decl_clean := fun _ _ => rfl
  decl_new := fun _ h => by cases h
  row_closed := fun _ _ _ _ _ => rfl
  decl_ty_clean := fun n d hd => by
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact cleanTerm_none_iff.mpr fun i hi => (noFrees_of_closed (hE.tyClosed n d' hr) i hi).elim
  decl_def_clean := fun n d val hints hd _ hk => by
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact cleanTerm_none_iff.mpr fun i hi => (noFrees_of_closed (hE.valueClosed n d' val hints hr hk) i hi).elim
  decl_rec_clean := fun n d np ni nm nmin rules k ind r hd hk hm => by
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact cleanTerm_none_iff.mpr fun i hi =>
      (noFrees_of_closed (hE.rhsClosed n d' np ni nm nmin rules k ind r hr hk hm) i hi).elim

/-- The locals of context `c` in `T` whose indices are allowed have clean types and values. -/
def LocalsClean (W : World) (T : LocalTable) (c : Nat) (S_new : U32 → Bool) (F_ok : Nat → Prop) : Prop :=
  ∀ lid l, T c lid = some l → F_ok l.index →
    CleanVal W S_new F_ok l.ty ∧ ∀ e, l.value = some e → CleanTerm W S_new F_ok e

/-- A world closed under its rows without the names `S_new`, whose known constants avoid `S_new`, with
a local table whose locals of context `c` with allowed indices are clean. -/
def CleanWorld (W : World) (T : LocalTable) (c : Nat) (S_new : U32 → Bool) (F_ok : Nat → Prop) : Prop :=
  WorldSubClosed W W S_new ∧ KnownClean W S_new ∧ LocalsClean W T c S_new F_ok

/-- A replayed judgment on clean inputs has clean outputs. -/
theorem clean_out {W : World} {T : LocalTable} {Δ : Ctx} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    (hW : CleanWorld W T Δ.context S_new F_ok) {f : Form}
    (h : Replays W T Δ f) (hin : CleanInputs W S_new F_ok f) : CleanOutputs W S_new F_ok f :=
  (replays_strengthen_stage1 (T₀ := fun c lid => (T c lid).map (maskLocal W S_new F_ok)) hW.1
    hW.2.1 ⟨fun lid l hl _ => by simp [hl], fun lid l hl hf => (hW.2.2 lid l hl hf).1,
      fun lid l e hl hf hv => (hW.2.2 lid l hl hf).2 e hv⟩ h hin).1

/-- A judgment with evidence in an earlier world and local table has clean outputs in a later clean
world on clean inputs. -/
theorem clean_out_ev {W₀ W : World} {T₀ T : LocalTable} {o : LocalOrigin} {Δ : Ctx} {S_new : U32 → Bool}
    {F_ok : Nat → Prop} {f : Form} (hev : Evidence W₀ T₀ o f) (ho : o.Allows Δ) (hX : WorldExtends W₀ W)
    (hT : LocalTable.Grows T₀ T) (hW : CleanWorld W T Δ.context S_new F_ok)
    (hin : CleanInputs W S_new F_ok f) : CleanOutputs W S_new F_ok f :=
  clean_out hW ((Evidence.replays hev ho).mono hX hT) hin

/-- What a term node needs to be clean given its children. -/
def TermNodeClean (W : World) (S_new : U32 → Bool) (F_ok : Nat → Prop) : expr_ast.Node → Prop
  | .Free v => F_ok v.val
  | .Const c _ => S_new c = false
  | .Proj o _ r => S_new o = false ∧ CleanTerm W S_new F_ok r
  | .App f a => CleanTerm W S_new F_ok f ∧ CleanTerm W S_new F_ok a
  | .Lam d b => CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b
  | .Pi d b => CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b
  | .Let t v b => CleanTerm W S_new F_ok t ∧ CleanTerm W S_new F_ok v ∧ CleanTerm W S_new F_ok b
  | .Str _ => StringKnownClean W S_new
  | _ => True

theorem CleanTerm.of_node {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {x : U32}
    {n : expr_ast.Node} (hx : W.node x = some n) (h : TermNodeClean W S_new F_ok n) : CleanTerm W S_new F_ok x := by
  refine ⟨fun c hc => ?_, fun i hi => ?_, fun hs => ?_⟩
  · cases hc with
    | const h0 => rw [hx] at h0; cases h0; exact h
    | projOwner h0 => rw [hx] at h0; cases h0; exact h.1
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2.1 _ hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs =>
      rw [hx] at h0; cases h0; exact h.1.1 _ hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.1 _ hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.1 _ hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 _ hs
  · cases hi with
    | free h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 _ hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs =>
      rw [hx] at h0; cases h0; exact h.1.2.1 _ hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 _ hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.2.1 _ hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2.1 _ hs
  · cases hs with
    | str h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2 hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs =>
      rw [hx] at h0; cases h0; exact h.1.2.2 hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2 hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.2.2 hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2.2 hs

/-- A term node structurally equal to a clean node is clean. -/
theorem CleanTerm.of_same {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {x : U32}
    {old n : expr_ast.Node} (hx : W.node x = some old) (hs : NodeSame old n) (h : TermNodeClean W S_new F_ok n) :
    CleanTerm W S_new F_ok x := by
  refine CleanTerm.of_node hx ?_
  cases old <;> cases n <;> simp_all [NodeSame, TermNodeClean]

#print axioms worldSubClosed_engine
#print axioms clean_out
#print axioms CleanTerm.of_same

end Layered.Check
