import Proof.Nbe.ReductionIotaMemo
import Proof.Nbe.ReductionQuotReads

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- An early reduction exit preserves the engine and produces no reduct. -/
def NoReductPost (W : World) (names : verified_arena.Arena env.NameKey) (G : Ghost) (Δ : Ctx) (self : nbe.Engine)
    (out : core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine) : Prop :=
  EnginePost W names G Δ self out (fun _ _ _ opt => ∀ v, opt = some v → False)

/-- A continuation retains the effects established by its preceding calls. -/
theorem EnginePost.prependBR {W names G Δ self en G1 Δ1 α out}
    {Q : Ctx → Ghost → Rd → α → Prop}
    (h : EnginePost W names G1 Δ1 en out Q)
    (hg : GhostExtends G G1 (Rd.ofEngine names self)) (hf : FrameGrows Δ Δ1)
    (hx : StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names en)) :
    EnginePost W names G Δ self out Q := by
  obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq⟩ := h
  exact ⟨G2, Δ2, hg.trans hg2 hx, hf.trans hf2, hi2, hx.trans hx2, hq⟩

/-- An exit without a reduct satisfies any postcondition on successful reducts. -/
theorem NoReductPost.toPost {W names G Δ self out} (h : NoReductPost W names G Δ self out)
    (Q : Ctx → Ghost → Rd → nbe.V → Prop) :
    EnginePost W names G Δ self out (fun d g R opt => ∀ v, opt = some v → Q d g R v) := by
  obtain ⟨G1, Δ1, hg, hf, hi, hx, hq⟩ := h
  exact ⟨G1, Δ1, hg, hf, hi, hx, fun opt ho v hv => (hq opt ho v hv).elim⟩

/-- Evidence persists through a continuation's frame and ghost growth. -/
theorem AtOrigin.afterBR {W G G' o Δ Δ' f} (h : AtOrigin G o Δ (fun d => Derives W d f))
    (hg : LocalTable.Grows G.locals G'.locals) (hf : FrameGrows Δ Δ') : AtOrigin G' o Δ' (fun d => Derives W d f) :=
  (h.grow hg).frameGrows hf

/-- A staged reduction either returns a value or exits without a reduct. -/
def IotaChoicePost (W : World) (names : verified_arena.Arena env.NameKey) (G : Ghost) (Δ : Ctx) (self : nbe.Engine)
    (Q : Ctx → Ghost → Rd → nbe.V → Prop)
    (choice : Sum (nbe.Engine × nbe.V)
      (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) : Prop :=
  match choice with
  | .inl (en, v) => EnginePost W names G Δ self (.Ok v, en) Q
  | .inr out => NoReductPost W names G Δ self out

/-- The K stage selects the forced constructor or exits without reducing. -/
noncomputable def iotaKChoice (fs : Proof.Core.Functions) (self : nbe.Engine)
    (induct : U32) (params : Usize) (k : Bool) (major : nbe.V) :
    Result (Sum (nbe.Engine × nbe.V)
      (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) := do
  if k then
    let (r, en) ← Proof.Core.k_constructor fs self induct params major
    match r with
    | .Ok opt => match opt with
      | none => ok (.inr (r, en))
      | some c => ok (.inl (en, c))
    | .Err _ => ok (.inr (r, en))
  else ok (.inl (self, major))

/-- The K stage retains the major premise's origin and scoping bounds. -/
theorem iotaKChoice_spec {W names fs} (ih : CoreSpec W names fs)
    {self induct params k major choice} (h : iotaKChoice fs self induct params k major = ok choice)
    {G Δ m} (hi : Inv W G Δ names self) (hm : ReadsVal (Rd.ofEngine names self) major m)
    (hb : m.Below Δ.depth) (hu : G.UsableVal Δ major) :
    IotaChoicePost W names G Δ self
      (fun d g => ValOut m.Below (G.handles.val major)
        (fun d' c => Derives W d' (.iotaK k induct params.val m c)) d g) choice := by
  unfold iotaKChoice at h
  cases k with
  | false =>
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hv => by
      cases hv
      exact ⟨m, hm, fun _ hk => hk, .refl _, fun _ _ _ _ _ => .iotaPlain⟩⟩
  | true =>
    dsimp! at h
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg, hf, hi1, hs, hq⟩ :=
      ih.k_constructor induct params self major _ hc G Δ m hi hm hb hu
    cases r with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ hv => by cases hv⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ hv _ hv' => by cases hv; cases hv'⟩
      | some c =>
        dsimp! at h
        cases Result.ok_injective h
        obtain ⟨C, hC, hbC, huC, hat⟩ := hq _ rfl c rfl
        exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ hv => by
          cases hv
          exact ⟨C, hC, hbC, huC, hat.mono (fun _ hd => .iotaKLike hd)⟩⟩

/-- The constructor recognizer inspects exactly the recorded head class. -/
theorem is_constructor_spec {names self v a b}
    (hr : ReadsVal (Rd.ofEngine names self) v a)
    (h : nbe.View.is_constructor
      ⟨self.t, self.s, self.nodes, self.meta, self.env, self.locals.deref, self.known⟩ v = ok b) :
    b = true ↔ IsCtorV a := by
  obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp hr.isSome
  obtain ⟨view, hv, hval⟩ := engine_view_val hs
  cases Result.ok_injective hv
  unfold nbe.View.is_constructor at h
  simp only [hval, bind_ok] at h
  cases hr with
  | neutral hv hh he =>
    rw [hv] at hs; cases hs
    cases hh <;> simp_all [IsCtorV]
    rename_i n ls cls us hl
    cases cls <;> simp_all [IsCtorV]
  | lam hv he | pi hv he | lamType hv hd he | sort hv hl | str hv | nat hv hn | unused hv =>
    rw [hv] at hs; cases hs
    simpa [IsCtorV] using congrArg (fun r => r = ok true) h.symm

/-- The eta stage expands a nonconstructor major when structure eta permits it. -/
noncomputable def iotaEtaChoice (fs : Proof.Core.Functions) (self : nbe.Engine)
    (induct : U32) (major : nbe.V) (b : Bool) :
    Result (Sum (nbe.Engine × nbe.V)
      (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) := do
  if b then ok (.inl (self, major))
  else
    let (r, en) ← Proof.Core.structure_eta fs self induct major
    match r with
    | .Ok c => ok (.inl (en, c))
    | .Err e => ok (.inr (.Err e, en))

/-- Eta selection retains the major premise's scope and origin. -/
theorem iotaEtaChoice_spec {W names fs} (ih : CoreSpec W names fs)
    {self induct major b choice} (h : iotaEtaChoice fs self induct major b = ok choice)
    {G Δ m} (hi : Inv W G Δ names self) (hm : ReadsVal (Rd.ofEngine names self) major m)
    (hb : m.Below Δ.depth) (hu : G.UsableVal Δ major)
    (hctor : b = true ↔ IsCtorV m) :
    IotaChoicePost W names G Δ self
      (fun d g => ValOut m.Below (G.handles.val major)
        (fun d' c => Derives W d' (.iotaEta induct m c)) d g) choice := by
  unfold iotaEtaChoice at h
  split at h
  · cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hv => by
      cases hv
      exact ⟨m, hm, fun _ hk => hk, .refl _, fun _ _ _ _ _ => .etaSame⟩⟩
  · rename_i hn
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg, hf, hi1, hs, hq⟩ :=
      ih.structure_eta self induct major _ hc G Δ m hi hm hb hu (fun hp => hn (hctor.mpr hp))
    cases r with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ hv => by cases hv⟩
    | Ok c =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg, hf, hi1, hs, fun _ hv => by cases hv; exact hq c rfl⟩

/-- Numeral expansion certifies the exact constructor representation. -/
def NeedsBR.NatConstructorSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ValContract W names (fun _ a b => match a with
    | .nat k => NatCtor W k b
    | _ => False) nbe.Engine.nat_constructor

/-- The literal stage expands a numeral or string before constructor inspection. -/
noncomputable def iotaLitChoice (fs : Proof.Core.Functions) (self : nbe.Engine)
    (major : nbe.V) (val : nbe.Val) :
    Result (Sum (nbe.Engine × nbe.V)
      (core.result.Result (Option nbe.V) error_ast.Error × nbe.Engine)) := do
  match val with
  | .Nat _ =>
    let (r, en) ← nbe.Engine.nat_constructor self major
    match r with
    | .Ok c => ok (.inl (en, c))
    | .Err e => ok (.inr (.Err e, en))
  | .Str _ =>
    let (r, en) ← Proof.Core.string_constructor fs self major
    match r with
    | .Ok c =>
      let (r', en') ← Proof.Core.whnf fs en c
      match r' with
      | .Ok c' => ok (.inl (en', c'))
      | .Err e => ok (.inr (.Err e, en'))
    | .Err e => ok (.inr (.Err e, en))
  | _ => ok (.inl (self, major))

/-- Literal expansion preserves scope, origin, and the literal-reduction judgment. -/
theorem iotaLitChoice_spec {W names fs} (ih : CoreSpec W names fs)
    (hnat : NeedsBR.NatConstructorSpec W names)
    {self major val choice} (h : iotaLitChoice fs self major val = ok choice)
    {G Δ a} (hi : Inv W G Δ names self) (ha : ReadsVal (Rd.ofEngine names self) major a)
    (hv : (Rd.ofEngine names self).slotVal major = some val)
    (hb : a.Below Δ.depth) (hu : G.UsableVal Δ major) :
    IotaChoicePost W names G Δ self
      (fun d g => ValOut a.Below (G.handles.val major)
        (fun d' c => Derives W d' (.iotaLit a c)) d g) choice := by
  unfold iotaLitChoice at h
  cases ha with
  | nat hs hn =>
    rw [hv] at hs; cases hs
    dsimp! at h
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg, hf, hi1, hx, hq⟩ := hnat self major _ hc G Δ _ hi (.nat hv hn) hb hu
    cases r with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg, hf, hi1, hx, fun _ hv => by cases hv⟩
    | Ok c =>
      dsimp! at h
      cases Result.ok_injective h
      obtain ⟨C, hC, hbC, huC, hat⟩ := hq c rfl
      exact ⟨G1, Δ1, hg, hf, hi1, hx, fun _ hv => by
        cases hv
        exact ⟨C, hC, hbC, huC, hat.mono (fun _ hd => .litNat hd)⟩⟩
  | str hs =>
    rw [hv] at hs; cases hs
    dsimp! at h
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg, hf, hi1, hx, hq⟩ :=
      ih.string_constructor self major _ hc G Δ _ hi (.str hv) hb hu
    cases r with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg, hf, hi1, hx, fun _ hv => by cases hv⟩
    | Ok c =>
      dsimp! at h
      obtain ⟨C, hC, hbC, huC, hatC⟩ := hq c rfl
      obtain ⟨⟨r', en'⟩, hw, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hx2, hq2⟩ :=
        ih.whnf en c _ hw G1 Δ1 C hi1 hC (hbC _ (hf.depth ▸ hb)) (huC _ (hf.usable hu))
      cases r' with
      | Err err =>
        dsimp! at h
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg.trans hg2 hx, hf.trans hf2, hi2, hx.trans hx2, fun _ hv => by cases hv⟩
      | Ok c' =>
        dsimp! at h
        cases Result.ok_injective h
        obtain ⟨C', hC', hbC', huC', hatC'⟩ := hq2 c' rfl
        have hatC := (hatC.grow hg2.locals).frameGrows hf2
        exact ⟨G2, Δ2, hg.trans hg2 hx, hf.trans hf2, hi2, hx.trans hx2, fun _ hv => by
          cases hv
          exact ⟨C', hC', fun k hk => hbC' k (hbC k hk), huC'.trans huC,
            fun d hc ho hp hs => .litStr (hatC d hc ho hp hs) (hatC' d hc (huC d ho) hp hs)⟩⟩
  | neutral hs hh he | lam hs he | pi hs he | lamType hs hd he | sort hs hl | unused hs =>
    rw [hv] at hs; cases hs
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hv => by
      cases hv
      exact ⟨_, by constructor <;> assumption, fun _ hk => hk, .refl _, fun _ _ _ _ _ => .litSame⟩⟩

end Kernel.Proof.Nbe
