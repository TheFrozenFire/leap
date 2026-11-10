import Proof.Nbe.Contracts
import Proof.QuoteBlock
import Proof.Nbe.NeedsBE
import Proof.Nbe.StringSupportBE
import Proof.Nbe.LevelSupport
import Proof.Nbe.AllocationBE
import Proof.Nbe.SortPrimitiveBE
import Proof.Nbe.TermGateBE
import Proof.Nbe.StructuralNames
import Proof.Nbe.ReductionDecl
import Proof.Nbe.InferAgreement

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Issued checking scopes exclude the unchecked and scope-independent stamps. -/
def IssuedScopeBoundsBT (G : Ghost) : Prop :=
  ∀ s ps, G.scopes s = some ps → 0 < s ∧ s < anyScope

/-- The fresh scope allocated by `Engine::new` is positive and below `ANY_SCOPE`. -/
theorem fresh_scope_boundsBT {n : Std.Usize} {i scope : Std.U32}
    (hi : nbe.id n = ok i) (hs : i + 1#u32 = ok scope) :
    0 < scope.val ∧ scope.val < anyScope := by
  have hb := id_lt_stuck hi
  have hadd := U32.add_spec (x := i) (y := 1#u32) (by scalar_tac)
  rw [hs, WP.spec_ok] at hadd
  have hany : anyScope = U32.max := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  rw [hany]
  change scope.val = i.val + 1 at hadd
  omega

/-- A full check supplies the inference cache evidence at the invariant's
issued checking scope. -/
theorem Inv.inferEvidence_checkedBT {W : World} {G : Ghost} {o : LocalOrigin} {Δ : Ctx}
    {names : verified_arena.Arena env.NameKey} {en : nbe.Engine}
    {σ : CEnv} {e : Std.U32} {τ : CVal} (hinv : Inv W G Δ names en)
    (h : AtOrigin G o Δ fun Δ' => InferD W Δ' .full σ e τ) :
    InferEvidence W G o Δ.scope σ e τ := by
  obtain ⟨hs, hpos, hlt⟩ := hinv.scope
  refine ⟨fun hz => by omega, fun ha => by omega, fun _ _ => ?_⟩
  exact ⟨Δ.params, hs, fun Δ' hc hp hsc ho => h Δ' hc ho hp hsc⟩

/-- The scope clause of the invariant holds for a freshly issued checking scope. -/
theorem fresh_scope_clauseBT {G : Ghost} {Δ : Ctx} {n : Std.Usize} {i scope : Std.U32}
    (hi : nbe.id n = ok i) (hs : i + 1#u32 = ok scope) (hΔ : Δ.scope = scope.val)
    (hissued : G.scopes Δ.scope = some Δ.params) :
    G.scopes Δ.scope = some Δ.params ∧ 0 < Δ.scope ∧ Δ.scope < anyScope := by
  exact ⟨hissued, hΔ ▸ (fresh_scope_boundsBT hi hs)⟩

/-- The unchecked cache stamp supplies exactly infer-only evidence. -/
theorem inferEvidence_zero_iffBT {W : World} {G : Ghost} {o : LocalOrigin}
    {σ : CEnv} {e : Std.U32} {τ : CVal} :
    InferEvidence W G o 0 σ e τ ↔ Evidence W G.locals o (.infer .io σ e τ) := by
  have hany : anyScope ≠ 0 := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.rMax]
  constructor
  · exact fun h => h.1 rfl
  · intro h
    exact ⟨fun _ => h, fun hz => False.elim (hany hz.symm),
      fun hz => False.elim (hz rfl)⟩

/-- A successful finite-map search returns one of its stored entries. -/
theorem search_memBT {K V Q : Type} (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q)
    (q : Q) {xs : List (K × V)} {p : K × V}
    (h : Kernel.Model.FiniteMap.search borrow eq q xs = ok (some p)) : p ∈ xs := by
  induction xs with
  | nil => simp [Kernel.Model.FiniteMap.search] at h
  | cons x xs ih =>
    unfold Kernel.Model.FiniteMap.search at h
    obtain ⟨k, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · cases Option.some.inj (Result.ok_injective h)
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Scope entries supplied to engine creation contain ordinary checking scopes. -/
def StoreScopeBoundsBT (s : nbe.Store) : Prop :=
  ∀ p ∈ s.scopes.contents.entries, 0 < p.2.val ∧ p.2.val < anyScope

/-- Engine creation selects an ordinary issued scope, either from the scope
map or by successful fresh allocation. -/
theorem engine_new_scope_boundsBT {t nodes metas env s params unsafe_ partial_ en}
    (hb : StoreScopeBoundsBT s)
    (h : nbe.Engine.new t nodes metas env s params unsafe_ partial_ = ok en) :
    0 < en.scope.val ∧ en.scope.val < anyScope := by
  unfold nbe.Engine.new at h
  obtain ⟨len, _, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨next, hn, h⟩ := bind_eq_ok h
  have hnext := fresh_scope_boundsBT hi hn
  obtain ⟨ps, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨entry, back⟩, he, h⟩ := bind_eq_ok h
  have hentry : ∀ o, entry = .Occupied o → 0 < o.value.val ∧ o.value.val < anyScope := by
    unfold std.collections.hash.map.HashMap.entry at he
    obtain ⟨found, hf, he⟩ := bind_eq_ok he
    cases found with
    | none =>
      simp only at he
      split at he
      · cases Result.ok_injective he
        intro o ho
        cases ho
      · simp at he
    | some p =>
      cases Result.ok_injective he
      intro o ho
      cases ho
      exact hb p (search_memBT _ _ _ hf)
  obtain ⟨⟨scope, orBack⟩, ho, h⟩ := bind_eq_ok h
  repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok] at h
    | (guard_cursor_bind h
       obtain ⟨value, called, h⟩ := bind_eq_ok h))
  cases Result.ok_injective h
  cases entry with
  | Occupied o =>
    simp only [std.collections.hash.map.Entry.or_insert] at ho
    cases Result.ok_injective ho
    exact hentry o rfl
  | Vacant o =>
    simp only [std.collections.hash.map.Entry.or_insert] at ho
    cases Result.ok_injective ho
    exact hnext

/-- The sort branch of read-back exports its level and installs a sort node
in the returned engine's term storage. -/
theorem quote_sort_closure_bodyBT (fs : Proof.Quote.Functions)
    {names : verified_arena.Arena env.NameKey} {self en : nbe.Engine} {v l l' e : Std.U32}
    {t : term.Terms} (hv : (Rd.ofEngine names self).slotVal v = some (.Sort l))
    (he : nbe.Engine.export_level self l = ok (l', en))
    (hn : term.Terms.node en.t (.Sort l') = ok (e, t)) :
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once
      (Proof.Quote.body fs) v self = ok (.Ok e, { en with t }) := by
  dsimp only [Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once,
    Proof.Quote.body]
  obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
  simp only [hv1, hv2, he, bind_ok]
  change (do
    let (i, terms) ← term.Terms.node en.t (.Sort l')
    ok (core.result.Result.Ok i, { en with t := terms })) = ok (core.result.Result.Ok e, { en with t })
  rw [hn]
  simp only [bind_ok]
  rfl

/-- A returned engine with a readable node absent from the fixed world cannot
satisfy the engine postcondition, on either success or a Rust error. -/
theorem enginePost_missing_nodeBT {α : Type} {W names G Δ self}
    {out : core.result.Result α nbe.Failure × nbe.Engine}
    {Q : Ctx → Ghost → Rd → α → Prop} {view : nbe.View} {e : Std.U32} {n : expr_ast.Node}
    (hv : nbe.Engine.view out.2 = ok view) (hn : nbe.View.node view e = ok n)
    (hmissing : W.node e = none) : ¬ EnginePost W names G Δ self out Q := by
  rintro ⟨_, _, _, _, hinv, _, _⟩
  have hnode := hinv.world.terms view e n hv hn
  rw [hmissing] at hnode
  cases hnode

/-- Universe constructors preserve the evaluator invariant and return the
natural valuation of the requested successor or impredicative maximum. -/
def UniverseConstructorsBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  (∀ self l i u' G Δ u, term.Universes.succ self.s.u l = ok (i, u') →
    Inv W G Δ names self → (Rd.ofEngine names self).LvlReads l u →
    Inv W G Δ names { self with s := { self.s with u := u' } } ∧
    EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names { self with s := { self.s with u := u' } }) ∧
    (Rd.ofEngine names { self with s := { self.s with u := u' } }).LvlReads i u.succ) ∧
  (∀ self l r i u' G Δ u v, term.Universes.imax self.s.u l r = ok (i, u') →
    Inv W G Δ names self → (Rd.ofEngine names self).LvlReads l u →
    (Rd.ofEngine names self).LvlReads r v →
    Inv W G Δ names { self with s := { self.s with u := u' } } ∧
    EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names { self with s := { self.s with u := u' } }) ∧
    (Rd.ofEngine names { self with s := { self.s with u := u' } }).LvlReads i (u.imax v))

/-- Binder entry for the level closure supplies a fresh rigid argument,
restores the caller's depth on errors and success, and retains binder evidence. -/
def UnderTypeLevelBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.type_level_closure_closure_call_once W names fs →
  ∀ self dom p out,
    nbe.Engine.under
      { call_once := Proof.Core.type_level.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs }
      self dom p = ok out →
    ∀ G Δ D P, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
      ReadsVal (Rd.ofEngine names self) p P → D.Below Δ.depth → P.Below Δ.depth →
      G.UsableVal Δ dom → G.UsableVal Δ p →
      EnginePost W names G Δ self out (fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.pairOrigin p dom) Δ' fun Δ'' =>
          ∃ k B, P.Below k ∧ D.Below k ∧ InstD W Δ'' P (.rigidVar k D) B ∧
            Derives W Δ'' (.level B u))

/-- Equality with the canonical zero level certifies both verdicts and
preserves the evaluator invariant, including the equality cache. -/
def LevelEqZeroBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self l answer en G Δ u, nbe.Engine.level_eq self l 0#u32 = ok (answer, en) →
    Inv W G Δ names self → (Rd.ofEngine names self).LvlReads l u →
    Inv W G Δ names en ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
    (answer = true ↔ u = Lvl.zero)

/-- Binder entry for the proposition closure supplies a fresh rigid argument
and restores the caller's depth while retaining the body proposition test. -/
def UnderPropBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.is_prop_type_closure_closure_call_once W names fs →
  ∀ self dom p out,
    nbe.Engine.under
      { call_once := Proof.Core.is_prop_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultBoolFailure.call_once fs }
      self dom p = ok out →
    ∀ G Δ D P, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
      ReadsVal (Rd.ofEngine names self) p P → D.Below Δ.depth → P.Below Δ.depth →
      G.UsableVal Δ dom → G.UsableVal Δ p →
      EnginePost W names G Δ self out (fun Δ' G' _ b =>
        AtOrigin G' (G.pairOrigin p dom) Δ' fun Δ'' =>
          ∃ k B, P.Below k ∧ D.Below k ∧ InstD W Δ'' P (.rigidVar k D) B ∧
            Derives W Δ'' (.isProp B b))

/-- Constant checking leaves the engine unchanged and certifies declaration
safety and allowed universe arguments whenever it succeeds. -/
def CheckConstantBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n l out, nbe.Engine.check_constant self n l = ok out →
    ∀ G Δ us, Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads l us →
      out.2 = self ∧ (out.1 = .Ok () →
        ∃ d, W.decl n = some d ∧ d.Safe ∧ ∀ u ∈ us, Δ.Allows u)

/-- Sort interning preserves the invariant and returns the represented sort
with an independent origin. -/
def SortValueBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self l v en G Δ u, nbe.Engine.sort self l = ok (v, en) →
    Inv W G Δ names self → (Rd.ofEngine names self).LvlReads l u →
    EnginePost W names G Δ self (.Ok v, en) (fun Δ' G' =>
      ValOut (fun _ => True) .independent (fun _ b => b = .sort u) Δ' G')

/-- Pushing a delayed lambda type retains its captured environment, domain
and local term dependencies. -/
def PushLamTypeBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self d env b v en G Δ D σ, nbe.Engine.push self (.LamType d env b) = ok (v, en) →
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) d D →
    EnvRep (Rd.ofEngine names self) env σ → D.Below Δ.depth → σ.Below Δ.depth →
    G.UsableVal Δ d → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length b →
    (W.node b).isSome → EnginePost W names G Δ self (.Ok v, en) (fun Δ' G' =>
      ValOut (fun k => D.Below k ∧ σ.Below k)
        (((G.handles.val d).join (G.handles.env env)).join (termOrigin W Δ b))
        (fun _ c => c = .lamType D σ b) Δ' G')

/-- Naming a constant at an empty universe slice returns its class-fitting
closed neutral value with an independent origin. -/
def NamedEmptyBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n levels v en G Δ, nbe.Engine.named self n levels = ok (v, en) →
    levels.val = [] → Inv W G Δ names self → (∃ nm, Spec.CNameReads self.env n nm) →
    EnginePost W names G Δ self (.Ok v, en) (fun Δ' G' =>
      ValOut (fun _ => True) .independent (fun _ c => W.Named n [] c) Δ' G')

/-- Successful known-constant lookup identifies the declared world constant. -/
def KnownConstantBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view k what n G Δ, nbe.Engine.view self = ok view →
    nbe.View.impl.known view k what = ok (.Ok n) → Inv W G Δ names self → W.Known k n

/-- The shared world invariant certifies successful known-constant lookup. -/
theorem knownConstant_of_worldBT (W : World) (names : verified_arena.Arena env.NameKey) : KnownConstantBT W names := by
  intro self view k what n G Δ hv hk hi
  exact hi.world.string_known hv hk

/-- Checking that a stored level is allowed certifies its parameter support. -/
def LevelAllowedBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self l G Δ u, Inv W G Δ names self → (Rd.ofEngine names self).LvlReads l u →
    term.Universes.level_allowed self.s.u l (alloc.vec.Vec.deref self.params) = ok true → Δ.Allows u

/-- Fresh-binder entry for a checked lambda restores the frame and retains
full inference of its captured body. -/
def UnderCheckedLamBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.checked_type_closure_closure_call_once W names fs →
  ∀ self dom env body out,
    nbe.Engine.under
      { call_once := Proof.Core.checked_type.closure.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs }
      self dom (env, body) = ok out →
    ∀ G Δ D σ, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
      EnvRep (Rd.ofEngine names self) env σ → D.Below Δ.depth → σ.Below Δ.depth →
      G.UsableVal Δ dom → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length body →
      EnginePost W names G Δ self out (fun Δ' G' _ _ =>
        AtOrigin G' (((G.handles.val dom).join (G.handles.env env)).join (termOrigin W Δ body)) Δ'
          fun Δ'' => ∃ k T, D.Below k ∧ σ.Below k ∧
            InferD W Δ'' .full (σ.push (.rigidVar k D)) body T)

/-- Fresh-binder entry for a checked Π restores the frame and retains the
body's full inference and sort level. -/
def UnderCheckedPiBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.checked_type_closure_closure_1_call_once W names fs →
  ∀ self dom env body out,
    nbe.Engine.under
      { call_once := Proof.Core.checked_type.closure.closure_1.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Failure.call_once fs }
      self dom (env, body) = ok out →
    ∀ G Δ D σ, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
      EnvRep (Rd.ofEngine names self) env σ → D.Below Δ.depth → σ.Below Δ.depth →
      G.UsableVal Δ dom → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length body →
      EnginePost W names G Δ self out (fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G'
          (((G.handles.val dom).join (G.handles.env env)).join (termOrigin W Δ body)) Δ'
          fun Δ'' => ∃ k T, D.Below k ∧ σ.Below k ∧
            InferD W Δ'' .full (σ.push (.rigidVar k D)) body T ∧ WhnfD W Δ'' T (.sort u))

/-- Fresh-binder entry for a delayed lambda type retains its instantiated
body's full type and sort level and restores the caller's frame. -/
def UnderCheckedLamTypeBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.checked_type_closure_closure_2_call_once W names fs →
  ∀ self dom p out,
    nbe.Engine.under
      { call_once := Proof.Core.checked_type.closure.closure_2.Insts.CoreOpsFunctionFnOncePairMut3EngineVResultU32Failure.call_once fs }
      self dom p = ok out →
    ∀ G Δ D σ body, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
      ReadsVal (Rd.ofEngine names self) p (.lamType D σ body) →
      D.Below Δ.depth → σ.Below Δ.depth → G.UsableVal Δ dom → G.UsableVal Δ p →
      EnginePost W names G Δ self out (fun Δ' G' R l =>
        ∃ u, R.LvlReads l u ∧ AtOrigin G' (G.pairOrigin p dom) Δ'
          fun Δ'' => ∃ k B T, D.Below k ∧ σ.Below k ∧
            InstD W Δ'' (.lamType D σ body) (.rigidVar k D) B ∧
            VTypeD W Δ'' .full B T ∧ WhnfD W Δ'' T (.sort u))

/-- Declaration lookup returns its world declaration and a closed stored type. -/
def DeclViewBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view n d G Δ, nbe.Engine.view self = ok view → nbe.View.decl view n = ok (.Ok d) →
    Inv W G Δ names self → ∃ di, W.decl n = some di ∧
      di.params.length = d.params.val.length ∧ di.ty = d.ty ∧ ¬ HasFree W di.ty

/-- The root substitution at matching declaration arity represents its universe instantiation and is independent of local contexts. -/
def SubstRootBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n l out, nbe.Engine.subst_root self n l = ok out → ∀ G Δ us di,
    Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads l us → W.decl n = some di →
    di.params.length = us.length →
    EnginePost W names G Δ self out (fun _ G' R root =>
      EnvRep R root (CEnv.root di.params us) ∧ G'.handles.env root = .independent)

/-- The checked string-list builder certifies each constructor in the literal's
character list and returns a closed, independent list value. -/
def StringListBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self s out, Proof.Core.string_list fs self s true = ok out → ∀ G Δ e,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) s (.str e) → G.UsableVal Δ s →
    EnginePost W names G Δ self out (fun Δ' G' => ValOut (fun _ => True) .independent
      (fun Δ'' L => ∃ str, W.node e = some (.Str str) ∧
        Derives W Δ'' (.strList true (alloc.sync.Arc.deref str).toList L)) Δ' G')

/-- The block's independent string-list contract supplies the typing caller directly. -/
theorem stringList_of_coreBT {W names fs} (ih : CoreSpec W names fs) : StringListBT W names fs := by
  intro self s out call G Δ e hi read usable
  obtain ⟨G', Δ', hg, hf, hinv, hx, hq⟩ :=
    ih.string_list_independent true self s out call G Δ (.str e) hi read trivial usable
  refine ⟨G', Δ', hg, hf, hinv, hx, fun v hv => ?_⟩
  obtain ⟨b, hb, hsc, hu, hd⟩ := hq v hv
  refine ⟨b, hb, hsc, hu, ?_⟩
  intro ctx hc ho hp hs
  obtain ⟨e', text, he, hn, hd⟩ := hd ctx hc ho hp hs
  cases he
  exact ⟨text, hn, hd⟩

/-- String constructor-name lookup preserves the invariant and identifies the
world's `String.ofList` declaration. -/
def StringPartsBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self out, nbe.Engine.string_parts self = ok out → ∀ G Δ, Inv W G Δ names self →
    EnginePost W names G Δ self out (fun _ _ _ parts => W.Known W.known.string_of_list parts.2.2.2.2)

/-- Evaluation's string-parts lookup certifies the constructor name without changing the engine. -/
theorem stringParts_of_worldBT (W : World) (names : verified_arena.Arena env.NameKey) :
    StringPartsBT W names := by
  intro self out h G Δ hi
  obtain ⟨he, hq⟩ := string_parts_spec hi.world h
  rcases out with ⟨r, en⟩
  dsimp at he
  subst en
  refine ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, ?_⟩
  intro parts hp
  rcases parts with ⟨ch, ni, co, cn, ol⟩
  exact (hq ch ni co cn ol hp).2.2.2.2

/-- Conversion against a named type certifies the particular represented operand.
The named type's class is the one used by the generated conversion call. -/
def ConvNamedBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self a b out, Proof.Core.conv_types fs self a b = ok out → ∀ G Δ A B n,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) a A →
    ReadsVal (Rd.ofEngine names self) b B → W.Named n [] B →
    A.Below Δ.depth → B.Below Δ.depth → G.UsableVal Δ a → G.UsableVal Δ b →
    EnginePost W names G Δ self out (fun Δ' G' _ answer => answer = true →
      AtOrigin G' (G.pairOrigin a b) Δ' fun Δ'' => ConvD W Δ'' A B ∨ ConvD W Δ'' B A)

/-- The recursive conversion contract certifies its actual named operand. -/
theorem convNamed_of_coreBT {W names fs} (ih : CoreSpec W names fs) : ConvNamedBT W names fs := by
  intro self a b out call G Δ A B n hi ha hb _ hda hdb hua hub
  exact ih.conv_types self a b out call G Δ A B hi ha hb hda hdb hua hub

/-- Materializing a head retains its payload and may replace a constant's recorded class. -/
inductive HeadMaterializesBT : CHead → CHead → Prop
  | same (h) : HeadMaterializesBT h h
  | const (n us c c') : HeadMaterializesBT (.const n us c) (.const n us c')

/-- A materialized constant carries a class consistent with the evaluator world. -/
def CHead.ClassFitsBT (W : World) : CHead → Prop
  | .const n _ c => W.ClassFits n c
  | _ => True

/-- Head typing does not inspect a constant's evaluation class. -/
theorem Derives.headTy_materializesBT {W Δ g h h' T}
    (hm : HeadMaterializesBT h h') (ht : Derives W Δ (.headTy g h T)) :
    Derives W Δ (.headTy g h' T) := by
  cases hm with
  | same => exact ht
  | const => cases ht with
    | headConst hd hl hs ht => exact .headConst hd hl hs ht

/-- Re-materializing a constant head relates the full neutral up to fitting class tags. -/
theorem HeadMaterializesBT.neutralVariant {W h h' spine}
    (materialized : HeadMaterializesBT h h') (fits : h'.ClassFitsBT W)
    (source : TagsFit W.ClassFits (.neutral h spine)) :
    TagVariant W.ClassFits (.neutral h spine) (.neutral h' spine) := by
  cases materialized with
  | same => exact source
  | const =>
    cases source with
    | neutral head rest =>
      cases head with
      | const old _ => exact .neutral (.const old fits) rest

/-- Head interning returns the same payload with some fitting constant class,
retaining the containing neutral's usable origin. -/
def HeadValueBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self h t en G Δ v ch sp, nbe.Engine.head_value self h = ok (t, en) →
    Inv W G Δ names self → (Rd.ofEngine names self).slotVal v = some (.Neutral h sp) →
    Reads (Rd.ofEngine names self) .head h ch →
    HeadOrigins G.handles (Rd.ofEngine names self) v h →
    (CVal.neutral ch []).Below Δ.depth → G.UsableVal Δ v →
    EnginePost W names G Δ self (.Ok t, en) (fun Δ' G' =>
      ValOut (CVal.neutral ch []).Below (G.handles.val v)
        (fun _ C => ∃ ch', HeadMaterializesBT ch ch' ∧ ch'.ClassFitsBT W ∧ C = .neutral ch' []) Δ' G')

/-- Diagnostic exact-tag materialization contract for constant projection prefixes. A stored opaque head can differ from the current class after declaration extension. -/
def ProjectionConstantHeadValueBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n l c t en G Δ v us sp g T,
    nbe.Engine.head_value self (.Const n l c) = ok (t, en) →
    Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral (.Const n l c) sp) →
    (∃ nm, Spec.CNameReads self.env n nm) → (Rd.ofEngine names self).LvlsReads l us →
    (CVal.neutral (.const n us c) []).Below Δ.depth → G.UsableVal Δ v →
    (∃ view, nbe.Engine.view self = ok view ∧ nbe.View.has_projections view sp = ok true) →
    AtOrigin G (G.handles.val v) Δ (fun Δ'' => Derives W Δ'' (.headTy g (.const n us c) T)) →
    EnginePost W names G Δ self (.Ok t, en) (fun Δ' G' =>
      ValOut (CVal.neutral (.const n us c) []).Below (G.handles.val v)
        (fun _ C => C = .neutral (.const n us c) []) Δ' G')

/-- Flattening the eliminations of a readable neutral preserves their order,
readings and inherited handle origins. -/
def NeutralElimsBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view v h sp es elims G Δ, nbe.Engine.view self = ok view →
    nbe.View.elims view sp = ok elims → Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral h sp) →
    Reads (Rd.ofEngine names self) .spine sp es →
    List.Forall₂ (fun x ce => Reads (Rd.ofEngine names self) .elim x ce ∧ ElimUseBT G (G.handles.val v) x)
      elims.data.val es

/-- Neutral-prefix interning retains the elimination reading and its inherited origin. -/
def NeutralAppBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self c e v en G Δ ch done ce o,
    nbe.Engine.neutral_app self c e = ok (v, en) → Inv W G Δ names self →
    ReadsVal (Rd.ofEngine names self) c (.neutral ch done) →
    Reads (Rd.ofEngine names self) .elim e ce →
    (G.handles.val c).Refines o → ElimUseBT G o e → o.Allows Δ →
    EnginePost W names G Δ self (.Ok v, en) (fun _ G' R v =>
      ReadsVal R v (.neutral ch (done ++ [ce])) ∧ (G'.handles.val v).Refines o)

/-- Binder-use inspection preserves the engine and certifies conservative use or definite absence. -/
def PiUsesBinderBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self p b en G Δ P, nbe.Engine.pi_uses_binder self p = ok (b, en) →
    Inv W G Δ names self → PiReadsBT (Rd.ofEngine names self) p P →
    en = self ∧ (b = true → PiUses W P) ∧ (b = false → PiAvoids W P)

/-- The reserved unused value is closed and has an independent origin. -/
def UnusedValueBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self G Δ, Inv W G Δ names self →
    ReadsVal (Rd.ofEngine names self) nbe.UNUSED .unused ∧
      G.handles.val nbe.UNUSED = .independent

/-- Initialized handle coherence supplies the reserved unused reading. -/
theorem unusedValue_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    UnusedValueBT W names := by
  intro self G Δ hi
  exact ⟨.unused hi.handles.unused.1, hi.handles.unused.2⟩

/-- The stored spine length is the length of its represented eliminations. -/
def SpineLengthBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view sp es len G Δ, nbe.Engine.view self = ok view →
    nbe.View.spine_len view sp = ok len → Inv W G Δ names self →
    Reads (Rd.ofEngine names self) .spine sp es → es.length = len.val

/-- Extracting neutral arguments certifies their order, readings, and inherited origins. -/
def NeutralArgsBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view v h sp es args G Δ, nbe.Engine.view self = ok view →
    nbe.View.args view sp = ok args → Inv W G Δ names self →
    (Rd.ofEngine names self).slotVal v = some (.Neutral h sp) →
    Reads (Rd.ofEngine names self) .spine sp es →
    ∃ As, appArgs es = some As ∧
      List.Forall₂ (fun a A => ReadsVal (Rd.ofEngine names self) a A ∧
        (G.handles.val a).Refines (G.handles.val v)) args.data.val As

/-- Declaration viewing preserves the declaration's complete world record. -/
def DeclKindBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view n d G Δ, nbe.Engine.view self = ok view → nbe.View.decl view n = ok (.Ok d) →
    Inv W G Δ names self → ∃ di, W.decl n = some di ∧ di.kind = d.kind

/-- The shared world invariant certifies declaration-kind lookup. -/
theorem declKind_of_worldBT (W : World) (names : verified_arena.Arena env.NameKey) : DeclKindBT W names := by
  intro self view n d G Δ hv hd hi
  exact hi.world.string_decl hv hd

/-- Fresh-binder entry for inferred lambdas restores the frame and retains full body inference. -/
def UnderInferLamBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.infer_compound_closure_call_once W names fs →
  ∀ self dom env body out, nbe.Engine.under
    { call_once := Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs }
    self dom (env, body) = ok out → ∀ G Δ D σ,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
    EnvRep (Rd.ofEngine names self) env σ → D.Below Δ.depth → σ.Below Δ.depth →
    G.UsableVal Δ dom → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length body →
    EnginePost W names G Δ self out (fun Δ' G' _ _ =>
      AtOrigin G' (((G.handles.val dom).join (G.handles.env env)).join (termOrigin W Δ body)) Δ'
        fun Δ'' => ∃ k T, D.Below k ∧ σ.Below k ∧ InferD W Δ'' .full (σ.push (.rigidVar k D)) body T)

/-- Fresh-binder entry for inferred Π types retains the body's inference and sort level. -/
def UnderInferPiBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.infer_compound_closure_1_call_once W names fs →
  ∀ self dom env body check out, nbe.Engine.under
    { call_once := Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once fs }
    self dom (env, check, body) = ok out → ∀ G Δ D σ,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
    EnvRep (Rd.ofEngine names self) env σ → D.Below Δ.depth → σ.Below Δ.depth →
    G.UsableVal Δ dom → G.UsableEnv Δ env → TermScoped W Δ.termLocals.length body →
    EnginePost W names G Δ self out (fun Δ' G' R l => ∃ u, R.LvlReads l u ∧
      AtOrigin G' (((G.handles.val dom).join (G.handles.env env)).join (termOrigin W Δ body)) Δ'
        fun Δ'' => ∃ k T, D.Below k ∧ σ.Below k ∧
          InferD W Δ'' (if check then .full else .io) (σ.push (.rigidVar k D)) body T ∧ WhnfD W Δ'' T (.sort u))

/-- Importing a term level yields its world reading and preserves the engine. -/
def ImportLevelBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self j l en G Δ, nbe.Engine.import_level self j = ok (l, en) → Inv W G Δ names self →
    ∃ u, W.level j = some u ∧ Inv W G Δ names en ∧
      EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧ (Rd.ofEngine names en).LvlReads l u

/-- Level substitution follows the represented environment's universe assignment. -/
def SubstLevelBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self env l r en G Δ σ u, nbe.Engine.subst_level self env l = ok (r, en) →
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → (Rd.ofEngine names self).LvlReads l u →
    Inv W G Δ names en ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      (Rd.ofEngine names en).LvlReads r (u.under σ)

/-- Local lookup returns the current frame's stored local and its origin. -/
def LocalLookupBT (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self i out G Δ, Proof.Core.«local» fs self i = ok out → Inv W G Δ names self →
    EnginePost W names G Δ self out (fun Δ' G' R v => ∃ l,
      ReadsVal R v (l.code i.val) ∧ Closed (l.code i.val) ∧
      (G'.handles.val v).Refines (.dependent Δ.context) ∧
      AtOrigin G' (.dependent Δ.context) Δ' (fun Δ'' => Δ''.locals i.val = some l))

/-- Evaluation's local contract supplies the local lookup evidence used by inference. -/
theorem localLookup_of_coreBT {W names fs} (ih : CoreSpec W names fs) : LocalLookupBT W names fs := by
  intro self i out G Δ h hi
  obtain ⟨G', Δ', hg, hf, hi', hx, hq⟩ := ih.local self i out h G Δ hi
  refine ⟨G', Δ', hg, hf, hi', hx, fun v hv => ?_⟩
  obtain ⟨a, ha, hs, ho, hat⟩ := hq v hv
  obtain ⟨l, hl, rfl⟩ := hat.here hi'.current (by simp [LocalOrigin.Allows, hf.context])
  refine ⟨l, ha, fun k => hs k trivial, ho, ?_⟩
  intro Δ'' hc hu hp hscope
  obtain ⟨l', hl', heq⟩ := hat Δ'' hc hu hp hscope
  have he : l' = l := by
    cases l; cases l'
    simp only [LocalCode.code, CVal.neutral.injEq, CHead.loc.injEq] at heq
    rcases heq with ⟨⟨rfl, _, rfl, rfl⟩, _⟩
    rfl
  simpa only [he] using hl'

/-- Spine metadata in the invariant supplies the length used by projection typing. -/
theorem spineLength_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    SpineLengthBT W names := by
  intro self view sp es len G Δ hv hlen hi hr
  cases Result.ok_injective hv
  exact (spine_len_spec hi.store.spines hr hlen).symm

/-- String literal interning preserves the represented term handle. -/
def StringLiteralBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self e s v en G Δ, nbe.Engine.literal self e = ok (v, en) →
    Inv W G Δ names self → W.node e = some (.Str s) →
    EnginePost W names G Δ self (.Ok v, en) (fun Δ' G' =>
      ValOut (fun _ => True) .independent (fun _ a => a = .str e) Δ' G')

/-- Reading a constant's level list retains its declaration-world arguments. -/
def ConstLevelsBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self e n tus l en G Δ, nbe.Engine.const_levels self e = ok (l, en) →
    Inv W G Δ names self → W.node e = some (.Const n tus) →
    ∃ us, W.args tus = some us ∧ Inv W G Δ names en ∧
      EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧ (Rd.ofEngine names en).LvlsReads l us

/-- List substitution follows the represented environment's universe assignment. -/
def SubstListBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self env l r en G Δ σ us, nbe.Engine.subst_list self env l = ok (r, en) →
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → (Rd.ofEngine names self).LvlsReads l us →
    Inv W G Δ names en ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      (Rd.ofEngine names en).LvlsReads r (us.map (·.under σ))

/-- Environment normalization preserves term agreement, binder bounds and origin. -/
def KeyEnvBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self env e out G Δ σ, nbe.Engine.key_env self env e = ok out →
    Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ → σ.Below Δ.depth → G.UsableEnv Δ env →
    EnginePost W names G Δ self out (fun _ G' R key => ∃ σ', EnvRep R key σ' ∧
      (∀ k, σ.Below k → σ'.Below k) ∧ (G'.handles.env key).Refines (G.handles.env env) ∧ Agree W e σ σ')

/-- A negative local-occurrence query excludes free local nodes from the term. -/
def HasFreeBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view e b G Δ, nbe.Engine.view self = ok view → nbe.View.has_free view e = ok b →
    Inv W G Δ names self → TermScoped W Δ.termLocals.length e → b = false → ¬ HasFree W e

/-- Closed monomorphic term metadata certifies full inference's independence
of checking parameters and scope; local-table contents remain fixed. -/
def ScopeIndependentInferBT (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view e G Δ, nbe.Engine.view self = ok view → nbe.View.loose view e = ok 0#u64 →
    nbe.View.polymorphic view e = ok false → Inv W G Δ names self →
    ∀ Δ' ps sc σ T, InferD W Δ' .full σ e T → InferD W (Δ'.rescope ps sc) .full σ e T

/-- Inference of a term without free locals transports from its normalized
key to an agreeing environment while retaining the returned captured type. -/
def InferAgreementBT (W : World) : Prop :=
  ∀ Δ g σ σ' e T, (∀ i l, Δ.locals i = some l → l.ty.Below 0) →
    ¬ HasFree W e → Agree W e σ σ' → InferD W Δ g σ e T → InferD W Δ g σ' e T

/-- Syntax inference transports across captured-environment agreement. -/
theorem inferAgreement_of_rigidFreeBT (W : World) : InferAgreementBT W := by
  intro Δ g σ σ' e T hf _ hA h
  exact h.agree_of_rigidFree hf hA

/-- Allocating a delayed lambda type preserves its represented parts and occupied body. -/
theorem pushLamType_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    PushLamTypeBT W names := by
  intro self d env b v en G Δ D σ hp hi hd he hD hσ hud hue hscope hroot
  let o := ((G.handles.val d).join (G.handles.env env)).join (termOrigin W Δ b)
  obtain ⟨hv, vals, hvals, hen⟩ := push_structure hp
  have hx : StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names en) := by
    rw [hen]
    apply StoreExtends.appendVals
    intro i slot hs
    rw [hvals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1]
    exact hs
  have hne : d ≠ v := by
    intro eq
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hd.isSome
    obtain ⟨slot, hs, _⟩ := Option.map_eq_some_iff.mp hval
    have hb := (List.getElem?_eq_some_iff.mp hs).1
    change d.val < self.s.vals.val.length at hb
    rw [eq, hv] at hb
    omega
  have hoD : (G.handles.val d).Refines o :=
    (LocalOrigin.Refines.join_left _ _).trans (LocalOrigin.Refines.join_left _ _)
  have hoE : (G.handles.env env).Refines o :=
    (LocalOrigin.Refines.join_right hud hue).trans (LocalOrigin.Refines.join_left _ _)
  have hparts : SlotOrigins W (G.withVal v o).handles (Rd.ofEngine names en) v (.LamType d env b) := by
    simp only [SlotOrigins, Ghost.withVal, Function.update_self, Function.update_of_ne hne]
    refine ⟨hx.isSome_val hd.isSome, hoD, hx.isSome_env he.isSome, hoE, ?_⟩
    intro hfree
    simp only [o, termOrigin, ite_eq_left hfree]
    cases G.handles.val d <;> cases G.handles.env env <;> simp [LocalOrigin.join]
  obtain ⟨hi', hg, hx', hr⟩ := hi.push hp o hparts (by intros; contradiction)
    hscope (by intros; contradiction) (by intros; contradiction) hroot
  refine ⟨G.withVal v o, Δ, hg, .refl _, hi', hx'.issued (EvaluatorIssuance.push (G := G) (o := o) hp (fun c equal =>
      (LocalOrigin.activeContext (LocalOrigin.join_allows (LocalOrigin.join_allows hud hue)
        (termOrigin_allows W Δ b)) equal).trans hi.frame.context)), fun result hresult => ?_⟩
  cases hresult
  refine ⟨.lamType D σ b, .lamType hr (hd.mono hx') (he.mono hx'),
    fun k hk => hk, ?_, fun _ _ _ _ _ => rfl⟩
  simp only [Ghost.withVal, Function.update_self]
  exact .refl _

/-- Universe constructors preserve the store invariant and their semantic level readings. -/
theorem universeConstructors_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    UniverseConstructorsBT W names := by
  constructor
  · intro self l i u' G Δ u hc hi hu
    obtain ⟨cu, hcu, rfl⟩ := hu
    obtain ⟨he, hr⟩ := Levels.succ_spec hi.store.universes.storage hcu hc
    have hw := Levels.level_wf hi.store.universes (.succ hcu) hc
    refine ⟨hi.levelStore u' self.s.lists self.s.list_ids self.s.level_eqs he hw
      (fun _ _ h => h) hi.cache.listIds (hi.cache.levelEqs.mono he) hi.store.bounds.lists,
      (StoreExtends.levelStore _ _ _ _ _ he (fun _ _ h => h)).issued, .succ cu, hr, rfl⟩
  · intro self l r i u' G Δ u v hc hi hu hv
    obtain ⟨cu, hcu, rfl⟩ := hu
    obtain ⟨cv, hcv, rfl⟩ := hv
    obtain ⟨hw, he, hr⟩ := Levels.imax_spec hi.store.universes hcu hcv hc
    refine ⟨hi.levelStore u' self.s.lists self.s.list_ids self.s.level_eqs he hw
      (fun _ _ h => h) hi.cache.listIds (hi.cache.levelEqs.mono he) hi.store.bounds.lists,
      (StoreExtends.levelStore _ _ _ _ _ he (fun _ _ h => h)).issued, ?_⟩
    obtain ⟨c, hc, heval⟩ := hr
    exact ⟨c, hc, funext fun φ => (heval φ).symm⟩

/-- The generated parameter check certifies semantic support in the current frame. -/
theorem levelAllowed_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    LevelAllowedBT W names := by
  intro self l G Δ u hi hu h
  obtain ⟨cu, hcu, rfl⟩ := hu
  have hp : Levels.ParamsRead names self.params.val Δ.params := by
    rw [hi.world.nameKeys]
    exact hi.frame.params
  intro φ ψ hagree
  exact Levels.allowed_eval_ext (ps := alloc.vec.Vec.deref self.params) hi.store.universes.storage hcu
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hp)
    (by simpa only [term.Universes.level_allowed] using h) hagree

/-- Flattened eliminations retain readings and the containing neutral's origin. -/
theorem neutralElims_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    NeutralElimsBT W names := by
  intro self view v h sp es elims G Δ hv he hi hs hr
  cases Result.ok_injective hv
  have reads := elims_spec hr he
  have origins := elims_origins hi.handles hr (hi.handles.part (.neutral hs)) he
  apply List.forall₂_iff_get.mpr
  refine ⟨reads.length_eq, ?_⟩
  intro i hx hy
  have reading := (List.forall₂_iff_get.mp reads).2 i hx hy
  refine ⟨reading, ?_⟩
  change ElimUseBT G (G.handles.val v) elims.data.val[i]
  cases hel : elims.data.val[i] with
  | App a => exact origins a (hel ▸ List.getElem_mem hx)
  | Proj n f => trivial

/-- Extracted arguments retain readings and the containing neutral's origin. -/
theorem neutralArgs_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    NeutralArgsBT W names := by
  intro self view v h sp es args G Δ hv ha hi hs hr
  cases Result.ok_injective hv
  obtain ⟨As, he, reads⟩ := args_spec hr ha
  have origins := args_origins hi.handles hr (hi.handles.part (.neutral hs)) ha
  refine ⟨As, he ▸ appArgs_appElims As, ?_⟩
  apply List.forall₂_iff_get.mpr
  refine ⟨reads.length_eq, ?_⟩
  intro i hx hy
  exact ⟨(List.forall₂_iff_get.mp reads).2 i hx hy,
    origins _ (List.getElem_mem hx)⟩

/-- Sort interning supplies the independent sort value used by typing. -/
theorem sortValue_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    SortValueBT W names := by
  intro self l v en G Δ u hc hi hu
  obtain ⟨⟨G', Δ', hg, hf, hi', hx, hq⟩, _⟩ := NeedsBE.sort_spec W names self l v en hc G Δ u hi hu
  refine ⟨G', Δ', hg, hf, hi', hx, fun r hr => ?_⟩
  obtain ⟨hv, ho⟩ := hq r hr
  exact ⟨.sort u, hv, fun _ _ => trivial, by rw [ho]; exact .refl _, fun _ _ _ _ _ => rfl⟩

/-- The scoped term gate supplies the negative free-local query used by inference. -/
theorem hasFree_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    HasFreeBT W names := by
  intro self view e b G Δ hv hb hi hs hf hfree
  have htrue := (has_free_scoped hi hv hs hb).mpr hfree
  rw [hf] at htrue
  cases htrue

/-- Declaration lookup supplies the installed type syntax and structural parameter count. -/
theorem declView_of_invBT (W : World) (names : verified_arena.Arena env.NameKey) :
    DeclViewBT W names := by
  intro self view n d G Δ hv hd hi
  cases Result.ok_injective hv
  obtain ⟨di, hdi, hread⟩ := hi.world.declRead hd
  obtain ⟨ci, installed⟩ := hi.world.installedDecl (view_decl_lookup hd)
  cases installed with
  | decl value kind =>
    exact ⟨di, hdi, hread.params.length_eq.symm, hread.ty,
      hread.ty.symm ▸ hi.noFree_of_noLocals value.type⟩

end Kernel.Proof.Nbe
