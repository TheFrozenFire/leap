import Proof.Nbe.LocalContext

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Usable store handles

A handle's origin says in which frames its reading, and every memo or cache
entry keyed by it, may be used: everywhere, or in the current frames of one
local context. A reader may return a cached result only where its key is
usable, and the result is then usable there too. The origins of a handle's
parts, and of the results cached for it, refine its own. -/

/-- Term `e` contains a `Free` node. -/
inductive HasFree (W : World) : Std.U32 → Prop
  | free {e i} : W.node e = some (.Free i) → HasFree W e
  | sub {e n c} : W.node e = some n → c ∈ nodeChildren n → HasFree W c → HasFree W e

open Classical in
/-- The origin of evaluating or inferring term `e` in frame `Δ`: a term with a
local depends on the frame's local context. -/
noncomputable def termOrigin (W : World) (Δ : Ctx) (e : Std.U32) : LocalOrigin :=
  if HasFree W e then .dependent Δ.context else .independent

theorem termOrigin_allows (W : World) (Δ : Ctx) (e : Std.U32) : (termOrigin W Δ e).Allows Δ := by
  unfold termOrigin; split <;> trivial

theorem termOrigin_closed {W : World} {Δ : Ctx} {e : Std.U32} (h : ¬ HasFree W e) :
    termOrigin W Δ e = .independent := by
  unfold termOrigin; simp [h]

/-- A term's origin refines a usable origin that is dependent whenever the
term has a local. -/
theorem termOrigin_refines {W : World} {Δ : Ctx} {o : LocalOrigin} {e : Std.U32}
    (hu : o.Allows Δ) (hf : HasFree W e → o ≠ .independent) : (termOrigin W Δ e).Refines o := by
  by_cases h : HasFree W e
  · unfold termOrigin; simp only [h, if_true]
    intro Δ' h'
    cases o with
    | independent => exact absurd rfl (hf h)
    | dependent c =>
      have hu : Δ.context = c := hu
      have h' : Δ'.context = c := h'
      show Δ'.context = Δ.context
      rw [h', hu]
  · rw [termOrigin_closed h]; exact LocalOrigin.Refines.independent _

/-- The origins of the parts of a neutral's head refine the value's. -/
def HeadOrigins (H : Handles) (R : Rd) (v : nbe.V) : nbe.Head → Prop
  | .Var _ ty => (R.slotVal ty).isSome ∧ (H.val ty).Refines (H.val v)
  | .Local i => ∃ info, R.s.locals.val[i.val]? = some info ∧ (R.slotVal info.ty).isSome ∧
      (H.val info.ty).Refines (H.val v) ∧
      R.slotVal info.head = some (.Neutral (.Local i) 0#u32) ∧
      (H.val info.head).Refines (H.val v)
  | .Const .. => True

/-- The parts of a slot's value exist and have origins refining the value's;
a closure over a term with a local is dependent. -/
def SlotOrigins (W : World) (H : Handles) (R : Rd) (v : nbe.V) : nbe.Val → Prop
  | .Neutral h sp => (R.s.spines.val[sp.val]?).isSome ∧ (H.spine sp).Refines (H.val v) ∧
      HeadOrigins H R v h
  | .Lam d env b | .Pi d env b => (R.envAt env).isSome ∧ (H.env env).Refines (H.val v) ∧
      (HasFree W d ∨ HasFree W b → H.val v ≠ .independent)
  | .LamType dv env b => (R.slotVal dv).isSome ∧ (H.val dv).Refines (H.val v) ∧
      (R.envAt env).isSome ∧ (H.env env).Refines (H.val v) ∧ (HasFree W b → H.val v ≠ .independent)
  | _ => True

/-- Every local-headed value is tagged with a local context. The part-origin
clauses propagate this tag to all values capturing it. -/
def LocalHeads (H : Handles) (R : Rd) : Prop :=
  ∀ v i sp, R.slotVal v = some (.Neutral (.Local i) sp) → H.val v ≠ .independent

/-- Local-head tags survive changes preserving slot values and their origins. -/
theorem LocalHeads.congr {H H' : Handles} {R R' : Rd} (h : LocalHeads H R)
    (hv : ∀ v, R'.slotVal v = R.slotVal v) (ho : H'.val = H.val) : LocalHeads H' R' := by
  intro v i sp hs
  rw [hv] at hs
  rw [ho]
  exact h v i sp hs

/-- Every framed environment references an occupied frame and every mask-selected captured slot is occupied. -/
def FrameStorage (R : Rd) : Prop :=
  ∀ (e : nbe.EnvId) node, R.s.envs.val[e.val]? = some node → node.frame ≠ nbe.NONE →
    ∃ fr, R.s.frames.val[node.frame.val]? = some fr ∧
      ∀ i, fr.mask.val.testBit i = true → (frameValue R.s fr i).isSome

/-- The handle origins are coherent with the store: every part of a value,
environment or spine exists and has an origin refining the whole's; the root
environment and the empty spine are independent. -/
structure HandlesOK (W : World) (H : Handles) (R : Rd) : Prop where
  slots : ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot →
    SlotOrigins W H R v slot.val
  envs : ∀ (e : nbe.EnvId) (node : nbe.EnvNode), R.s.envs.val[e.val]? = some node →
    (node.frame = nbe.NONE → node.len ≠ 0#u32 → (R.envAt node.parent).isSome ∧
      (R.slotVal node.value).isSome ∧ (H.env node.parent).Refines (H.env e) ∧
      (H.val node.value).Refines (H.env e)) ∧
    (node.frame ≠ nbe.NONE → ∀ fr, R.s.frames.val[node.frame.val]? = some fr →
      ∀ i v, fr.mask.val.testBit i → frameValue R.s fr i = some v →
        (R.slotVal v).isSome ∧ (H.val v).Refines (H.env e))
  spines : ∀ (sp : Std.U32) (node : nbe.SpineNode), sp ≠ 0#u32 → R.s.spines.val[sp.val]? = some node →
    (R.s.spines.val[node.prev.val]?).isSome ∧ (H.spine node.prev).Refines (H.spine sp) ∧
      ∀ a, node.elim = .App a → (R.slotVal a).isSome ∧ (H.val a).Refines (H.spine sp)
  root : H.env nbe.ROOT = .independent
  empty : H.spine 0#u32 = .independent
  localHeads : LocalHeads H R
  /-- The initialized unused slot has an independent origin. -/
  unused : R.slotVal nbe.UNUSED = some .Unused ∧ H.val nbe.UNUSED = .independent
  /-- Each stored substitution owns an independent empty environment using that substitution. -/
  substRoots : ∀ (i : U32) sb, R.s.substs.val[i.val]? = some sb →
    ∃ node, R.envAt sb.root = some node ∧ node.subst = i ∧ node.frame = nbe.NONE ∧
      node.len = 0#u32 ∧ H.env sb.root = .independent

/-- Value `v` is usable in frame `Δ`. -/
def Ghost.UsableVal (G : Ghost) (Δ : Ctx) (v : nbe.V) : Prop := (G.handles.val v).Allows Δ

/-- Environment `e` is usable in frame `Δ`. -/
def Ghost.UsableEnv (G : Ghost) (Δ : Ctx) (e : nbe.EnvId) : Prop := (G.handles.env e).Allows Δ

/-- The root environment is usable in every frame: the inputs of an engine
entry point, terms evaluated under it, are usable. -/
theorem HandlesOK.root_usable {W H R} (h : HandlesOK W H R) (G : Ghost) (hG : G.handles = H)
    (Δ : Ctx) : G.UsableEnv Δ nbe.ROOT := by
  unfold Ghost.UsableEnv; rw [hG, h.root]; trivial

/-- Relation `P` holds in every current frame origin `o` allows, at the
universe parameters and checking scope of `Δ`. -/
def AtOrigin (G : Ghost) (o : LocalOrigin) (Δ : Ctx) (P : Ctx → Prop) : Prop :=
  ∀ Δ'', Δ''.Current G.locals → o.Allows Δ'' → Δ''.params = Δ.params → Δ''.scope = Δ.scope → P Δ''

theorem AtOrigin.here {G o Δ P} (h : AtOrigin G o Δ P) (hc : Δ.Current G.locals) (ho : o.Allows Δ) :
    P Δ := h Δ hc ho rfl rfl

theorem AtOrigin.restrict {G a b Δ P} (ho : a.Refines b) (h : AtOrigin G a Δ P) :
    AtOrigin G b Δ P := fun Δ'' hc hb hp hs => h Δ'' hc (ho Δ'' hb) hp hs

theorem AtOrigin.mono {G o Δ} {P Q : Ctx → Prop} (h : AtOrigin G o Δ P) (hPQ : ∀ Δ, P Δ → Q Δ) :
    AtOrigin G o Δ Q := fun Δ'' hc ho hp hs => hPQ _ (h Δ'' hc ho hp hs)

/-- An unscoped judgment derived at the origin's frames of one scope is
evidence at every scope. -/
theorem AtOrigin.evidence {W G o Δ f} (h : AtOrigin G o Δ fun Δ'' => Derives W Δ'' f)
    (hu : f.Unscoped) : Evidence W G.locals o f := by
  intro Δ'' hc ho
  have hd := h (Δ''.rescope Δ.params Δ.scope) hc (by cases o <;> exact ho) rfl rfl
  exact hd.unscoped hu fun _ _ hl => hl

/-- A recorded comparison at its origin replays at every checking scope. -/
theorem AtOrigin.conversionEvidence {W G o Δ a b}
    (h : AtOrigin G o Δ fun d => ConvD W d a b ∨ ConvD W d b a) :
    ConversionEvidence W G.locals o a b := by
  intro d hc ho
  have hd := h (d.rescope Δ.params Δ.scope) hc (by cases o <;> exact ho) rfl rfl
  exact hd.imp (fun p => p.unscoped trivial fun _ _ hl => hl)
    (fun p => p.unscoped trivial fun _ _ hl => hl)

/-- An unordered congruence at its origin replays at every checking scope. -/
theorem AtOrigin.congruenceEvidence {W G o Δ a b}
    (h : AtOrigin G o Δ fun d => Derives W d (.cong a b) ∨ Derives W d (.cong b a)) :
    ∀ d, d.Current G.locals → o.Allows d →
      Derives W d (.cong a b) ∨ Derives W d (.cong b a) := by
  intro d hc ho
  have hd := h (d.rescope Δ.params Δ.scope) hc (by cases o <;> exact ho) rfl rfl
  exact hd.imp (fun p => p.unscoped trivial fun _ _ hl => hl)
    (fun p => p.unscoped trivial fun _ _ hl => hl)

/-- An actual congruence direction supplies its two conditional premises. -/
theorem Derives.cong_oriented {W Δ a b}
    (h : Derives W Δ (.cong a b) ∨ Derives W Δ (.cong b a)) :
    ∃ dir : Bool, (dir = true → Derives W Δ (.cong a b)) ∧
      (dir = false → Derives W Δ (.cong b a)) := by
  rcases h with h | h
  · exact ⟨true, fun _ => h, fun impossible => Bool.noConfusion impossible⟩
  · exact ⟨false, fun impossible => Bool.noConfusion impossible, fun _ => h⟩

/-- Recorded congruence persists through local-table growth in its actual direction. -/
theorem AtOrigin.grow_congruence {W G G' o Δ a b}
    (h : AtOrigin G o Δ fun d => Derives W d (.cong a b) ∨ Derives W d (.cong b a))
    (growth : LocalTable.Grows G.locals G'.locals) :
    AtOrigin G' o Δ fun d => Derives W d (.cong a b) ∨ Derives W d (.cong b a) := by
  intro d hc ho hp hs
  have hd := h (d.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  have frame : FrameExtends (d.restrictTo G.locals) d := by
    refine ⟨rfl, fun i l hl => ?_⟩
    rw [hc]
    exact growth _ _ _ hl
  exact hd.imp (fun p => p.locals_mono frame) (fun p => p.locals_mono frame)

/-- Derivations at the origin's frames persist when the frame gains locals. -/
theorem AtOrigin.grow {W G G' o Δ f} (hT : LocalTable.Grows G.locals G'.locals)
    (h : AtOrigin G o Δ fun Δ'' => Derives W Δ'' f) :
    AtOrigin G' o Δ fun Δ'' => Derives W Δ'' f := by
  intro Δ'' hc ho hp hs
  have hd := h (Δ''.restrictTo G.locals) rfl (by cases o <;> exact ho) hp hs
  refine hd.locals_mono ⟨rfl, fun i l hl => ?_⟩
  rw [hc]; exact hT _ _ _ hl

end Kernel.Proof.Nbe
