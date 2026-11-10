import Proof.Nbe.Contracts
import Proof.Nbe.GuardBE
import Proof.Nbe.ReductionSpines

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe.NeedsBC

/-- A nonsaturated term mask certifies every variable it omits. -/
def MaskSound (W : World) (self : nbe.Engine) : Prop :=
  ∀ view e mask, nbe.Engine.view self = ok view → (W.node e).isSome →
    nbe.View.mask view e = ok mask → mask ≠ scope_backend.ALL_VARIABLES →
    ∀ i, mask.val.testBit i = false → Avoids W e i

/-- Spine metadata agrees with the elimination sequence read from its links. -/
def SpineMetadata (R : Rd) : Prop :=
  ∀ sp (node : nbe.SpineNode) es,
    R.s.spines.val[sp.val]? = some node → Reads R .spine sp es →
      node.len.val = es.length ∧ node.projections.val =
        (es.filter fun | .app _ => false | .proj .. => true).length

/-- The shared store invariant certifies spine lengths and projection counts. -/
theorem spineMetadata {W R} (h : StoreInv W R) : SpineMetadata R := by
  intro sp node es hn hr
  obtain ⟨hl, hp⟩ := h.spines.reads hn hr
  refine ⟨hl, hp.trans ?_⟩
  rw [List.countP_eq_length_filter]
  congr 2

/-- The absent-argument scanner certifies every bit it returns. -/
def AbsentArgumentsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self n mask self', nbe.Engine.absent_arguments self n = ok (mask, self') →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self (.Ok mask, self') (fun _ _ _ result =>
        ∀ i, i < 64 → result.val.testBit i = true → AbsentArg W n i)

/-- Universe parameter construction preserves the engine invariant and reads
 each result at the corresponding structural parameter. -/
def ParameterLevelsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self (ps : alloc.vec.Vec Std.U32) cps levels u,
    List.Forall₂ (Spec.CNameReads self.env) ps.val cps →
    term.Universes.param_levels self.s.u (alloc.vec.Vec.deref ps) = ok (levels, u) →
    ∀ G Δ, Inv W G Δ names self →
      EnginePost W names G Δ self
        (.Ok levels, { self with s := { self.s with u } })
        (fun _ _ R result => List.Forall₂ R.LvlReads result.val (paramLevels cps))

/-- Level-list interning preserves the invariant and the supplied readings. -/
def LevelListSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self levels l self', nbe.Engine.list self levels = ok (l, self') →
    ∀ G Δ us, Inv W G Δ names self →
      List.Forall₂ (Rd.ofEngine names self).LvlReads levels.val us →
      EnginePost W names G Δ self (.Ok l, self') (fun _ _ R result => R.LvlsReads result us)

/-- Equality with the store's zero level decides semantic zero and preserves the engine invariant. -/
def LevelEqZeroSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self l equal self', nbe.Engine.level_eq self l 0#u32 = ok (equal, self') →
    ∀ G Δ u, Inv W G Δ names self → (Rd.ofEngine names self).LvlReads l u →
      EnginePost W names G Δ self (.Ok equal, self') (fun _ _ _ b => b = true ↔ u = Lvl.zero)

/-- The binder primitive lifts a verified telescope continuation using a
 rigid variable fresh for its captured type and domain. -/
def TelescopeBinderSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.telescope_signature_closure_call_once W names fs →
  ∀ self dom p k out,
    nbe.Engine.under
      ⟨Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once fs⟩
      self dom (p, k) = ok out →
    ∀ G Δ P D, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) dom D → P.Below Δ.depth → D.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ dom →
      EnginePost W names G Δ self out (fun _ G' _ sig =>
        ∀ i, i < 64 → sig.argument_props.val.testBit i = true →
          ∀ Δ'', Δ''.Current G'.locals → (G.pairOrigin p dom).Allows Δ'' →
            ∃ x B, P.Below x ∧ D.Below x ∧
              InstD W Δ'' P (.rigidVar x D) B ∧
              Derives W Δ'' (.teleArg B (k.val + 1) i))

/-- The binder primitive lifts a verified codomain comparison at a variable
 fresh for both Π codes and both domains. -/
def PiBinderSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.conv_pis_closure_call_once W names fs →
  ∀ self dom p q out,
    nbe.Engine.under
      ⟨Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs⟩
      self dom (p, q) = ok out →
    ∀ G Δ P Q D (E : CVal), Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) dom D →
      P.Below Δ.depth → Q.Below Δ.depth → D.Below Δ.depth → E.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ dom →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val dom)) Δ' fun Δ'' =>
          ∃ x B C, P.Below x ∧ Q.Below x ∧ D.Below x ∧ E.Below x ∧
            InstD W Δ'' P (.rigidVar x D) B ∧ InstD W Δ'' Q (.rigidVar x D) C ∧
            (ConvD W Δ'' B C ∨ ConvD W Δ'' C B))

/-- The binder primitive lifts a verified lambda continuation at a variable
 fresh for both closures and both domains. -/
def LambdaBinderSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.conv_lambdas_closure_call_once W names fs →
  ∀ self dom p q out,
    nbe.Engine.under
      ⟨Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs⟩
      self dom (p, q) = ok out →
    ∀ G Δ P Q D (E : CVal), Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
      ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) dom D →
      P.Below Δ.depth → Q.Below Δ.depth → D.Below Δ.depth → E.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ dom → IsLam P → IsLam Q →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val dom)) Δ' fun Δ'' =>
          ∃ x B C, P.Below x ∧ Q.Below x ∧ D.Below x ∧ E.Below x ∧
            Derives W Δ'' (.apply P (.rigidVar x D) B) ∧
            Derives W Δ'' (.apply Q (.rigidVar x D) C) ∧
            Derives W Δ'' (.lamBodies P Q (.rigidVar x D) B C) ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B))

/-- The binder primitive lifts a verified eta continuation at a variable
 fresh for the lambda, neutral, function type and both domains. -/
def EtaBinderSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.conv_eta_closure_call_once W names fs →
  ∀ self dom p q out,
    nbe.Engine.under
      ⟨Proof.Core.conv_eta.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs⟩
      self dom (p, q) = ok out →
    ∀ G Δ d σ body h es (P D E : CVal), Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) p (.lam d σ body) →
      ReadsVal (Rd.ofEngine names self) q (.neutral h es) → ReadsVal (Rd.ofEngine names self) dom D →
      (CVal.lam d σ body).Below Δ.depth → (CVal.neutral h es).Below Δ.depth →
      P.Below Δ.depth → D.Below Δ.depth → E.Below Δ.depth →
      G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ dom →
      EnginePost W names G Δ self out (fun Δ' G' _ r => r = true →
        AtOrigin G' ((G.pairOrigin p q).join (G.handles.val dom)) Δ' fun Δ'' =>
          ∃ x B C TL TC ps sc, σ.Below x ∧ (CVal.neutral h es).Below x ∧
            P.Below x ∧ D.Below x ∧ E.Below x ∧
            Derives W Δ'' (.apply (.lam d σ body) (.rigidVar x D) B) ∧
            Derives W Δ'' (.apply (.neutral h es) (.rigidVar x D) C) ∧
            InferD W (Δ''.rescope ps sc) .full (σ.push (.rigidVar x D)) body TL ∧
            VTypeD W (Δ''.rescope ps sc) .full C TC ∧
            (ConvD W Δ'' TL TC ∨ ConvD W Δ'' TC TL) ∧ (ConvD W Δ'' B C ∨ ConvD W Δ'' C B))

/-- Reading a neutral spine's application arguments preserves their codes,
 scope bounds and handle origins. -/
def NeutralArgumentsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self v rh sp ch es args,
    Rd.slotVal (Rd.ofEngine names self) v = some (.Neutral rh sp) →
    ReadsVal (Rd.ofEngine names self) v (.neutral ch es) →
    nbe.View.args ⟨self.t, self.s, self.nodes, self.meta, self.env,
      alloc.vec.Vec.deref self.locals, self.known⟩ sp = ok args →
    ∀ G Δ key o, Inv W G Δ names self → ScopedBy key (.neutral ch es) →
      UsableBy o (G.handles.val v) →
      ∃ vs, appArgs es = some vs ∧ ArgsIn (Rd.ofEngine names self) G key o args.data.val vs

/-- Packed equality-cache keys identify an unordered pair of value handles. -/
def PairKey (key : U64) (x y : nbe.V) : Prop :=
  key.val = x.val * 2 ^ 32 + y.val ∨ key.val = y.val * 2 ^ 32 + x.val

/-- A positive closure-identity test certifies conversion and preserves the engine. -/
def SameClosureSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ConvContract W names nbe.Engine.same_closure

/-- An equality-cache hit supplies a conversion derivation in either orientation. -/
def EqualCacheReplaySpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self x y eager key t hit,
    Array.index_usize self.s.equal eager = ok t →
    table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t key = ok hit →
    hit.isSome = true → PairKey key x y →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → G.UsableVal Δ x → G.UsableVal Δ y →
      AtOrigin G (G.pairOrigin x y) Δ fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a

/-- The oriented evaluator contracts require the cache hit in the query orientation. -/
def OrientedCacheReplaySpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self x y eager key t hit,
    Array.index_usize self.s.equal eager = ok t →
    table.Table.get (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t key = ok hit →
    hit.isSome = true → PairKey key x y →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b →
      AtOrigin G (G.pairOrigin x y) Δ fun Δ'' => ConvD W Δ'' a b

/-- Recording a justified congruence verdict changes only comparison caches. -/
def RecordCongruenceSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self eager key same decided store,
    nbe.Store.record_congruence self.s eager key same decided = ok store →
    ∀ G Δ x y a b, Inv W G Δ names self → PairKey key x y →
      ReadsVal (Rd.ofEngine names self) x a → ReadsVal (Rd.ofEngine names self) y b →
      (same = true → AtOrigin G (G.pairOrigin x y) Δ fun Δ'' => ConvD W Δ'' a b ∨ ConvD W Δ'' b a) →
      Inv W G Δ names {self with s := store} ∧
        EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names {self with s := store})

/-- Fresh rigid-variable allocation preserves the engine and gives the new
 handle an origin usable wherever its type is. -/
def FreshSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self i dom v self', nbe.Engine.fresh self i dom = ok (v, self') →
    ∀ G Δ D, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) dom D →
      G.UsableVal Δ dom →
      EnginePost W names G Δ self (.Ok v, self') (fun _ G' R result =>
        ReadsVal R result (.rigidVar i.val D) ∧
          UsableBy (G.handles.val dom) (G'.handles.val result))

/-- The neutral-head test certifies head identity and preserves the evaluator. -/
def SameHeadSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self x y same self', nbe.Engine.same_head self x y = ok (same, self') →
    ∀ G Δ hx ex hy ey, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) x (.neutral hx ex) →
      ReadsVal (Rd.ofEngine names self) y (.neutral hy ey) →
      G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self (.Ok same, self') (fun _ _ _ result => result = true → SameHead hx hy)

/-- Recording the traversal's visited comparisons preserves the evaluator;
 positive entries have conversion evidence for every visited key. -/
def RecordComparisonsSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ iter self eager verdict self', nbe.Engine.conv_loop1 iter self eager verdict = ok self' →
    ∀ G Δ, Inv W G Δ names self →
      (verdict = true → ConversionBatch W G (Rd.ofEngine names self) iter.remaining) →
      Inv W G Δ names self' ∧ EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names self')

/-- Guarding the verified conversion continuation preserves its step contract. -/
def GuardedConvSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  Contract.conv_closure_call_once W names fs →
    ConvStepContract W names (fun self x y => nbe.Engine.guarded
      ⟨Proof.Core.conv.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultStepFailure.call_once fs⟩
      self (x, y))

/-- The recursion guard preserves a verified conversion transition. -/
theorem guardedConv (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : GuardedConvSpec W names fs := by
  intro hf self x y out h G Δ a b hi hx hy hba hbb hux huy
  unfold nbe.Engine.guarded at h
  obtain ⟨i, hiDepth, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi.recursionDepth i1, .refl _, fun _ h => by cases h⟩
  · obtain ⟨⟨r, self1⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg, hframe, hinv1, hstore, hq⟩ :=
      hf { self with depth := i } x y _ hc G Δ a b
        (hi.recursionDepth i) hx hy hba hbb hux huy
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg, hframe, hinv1.recursionDepth i1, hstore, hq⟩

/-- Numeral expansion preserves the engine and certifies its constructor code. -/
def NatConstructorSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ValContract W names (fun _ a b => match a with
    | .nat k => NatCtor W k b
    | _ => False) nbe.Engine.nat_constructor

/-- Numeral predecessor recognition preserves the evaluator and certifies its predecessor code. -/
def NatPredecessorSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self v result en, nbe.Engine.nat_predecessor self v = ok (result, en) →
    ∀ G Δ a, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) v a →
      a.Below Δ.depth → G.UsableVal Δ v →
      EnginePost W names G Δ self (.Ok result, en) (fun d g R r =>
        ∀ v', r = some v' → ValOut a.Below (G.handles.val v)
          (fun _ b => natPred W a = some b) d g R v')

/-- The read-only zero test certifies the literal or zero-constructor shape it recognizes. -/
def NatZeroSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self view v a, nbe.Engine.view self = ok view →
    ReadsVal (Rd.ofEngine names self) v a →
    ∀ G Δ, Inv W G Δ names self → nbe.View.nat_zero view v = ok true → NatZero W a

/-- The head test preserves the evaluator on arbitrary inputs, and positive tests expose matching neutral heads. -/
def SameHeadGeneralSpec (W : World) (names : verified_arena.Arena env.NameKey) : Prop :=
  ∀ self x y same en, nbe.Engine.same_head self x y = ok (same, en) →
    ∀ G Δ a b, Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) x a →
      ReadsVal (Rd.ofEngine names self) y b → G.UsableVal Δ x → G.UsableVal Δ y →
      EnginePost W names G Δ self (.Ok same, en) (fun _ _ _ r => r = true →
        ∃ hx ex hy ey, a = .neutral hx ex ∧ b = .neutral hy ey ∧ SameHead hx hy)

/-- The generated zero test recognizes a literal zero or the known zero constructor. -/
theorem natZero_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NatZeroSpec W names := by
  intro self view v a hv hr G Δ hi hz
  cases Result.ok_injective hv
  cases hr with
  | neutral hs hh hsp =>
    obtain ⟨view, hv, hval⟩ := engine_view_val hs
    cases Result.ok_injective hv
    unfold nbe.View.nat_zero at hz
    rw [hval] at hz
    simp only [bind_ok] at hz
    cases hh with
    | rigid => simp at hz
    | loc => simp at hz
    | @const n l c us hn hl =>
      dsimp! at hz
      cases hsp with
      | nil =>
        split at hz
        · cases c <;> try { have hbad : (false : Bool) = true := Result.ok_injective hz; cases hbad }
          change core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32
            (some n) self.known.nat_zero = ok true at hz
          cases hk : self.known.nat_zero with
          | none => simp [hk, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hz
          | some z =>
            simp only [hk, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
              core.cmp.impls.PartialEqU32.eq, Result.ok.injEq, decide_eq_true_eq] at hz
            subst z
            simpa only [NatZero, hi.world.known] using hk
        · simp at hz
      | @snoc sp node es e hne hn hs he =>
        repeat' split at hz <;> simp_all only [Result.ok.injEq, Bool.false_eq_true]
        all_goals exact False.elim (hne (by apply UScalar.eq_of_val_eq; rfl))
  | nat hs hn =>
    obtain ⟨view, hv, hval⟩ := engine_view_val hs
    cases Result.ok_injective hv
    unfold nbe.View.nat_zero at hz
    rw [hval] at hz
    simp only [bind_ok, lift] at hz
    obtain ⟨_, hindex, hz⟩ := bind_eq_ok hz
    have hindex' := vec_index hindex
    rw [U32.cast_Usize_val_eq] at hindex'
    obtain ⟨b, hb, rfl⟩ := hn
    rw [hb] at hindex'
    cases hindex'
    simpa [NatZero, lift, bind_ok,
      num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero] using hz
  | lam hs | pi hs | lamType hs | sort hs | str hs | unused hs =>
    obtain ⟨view, hv, hval⟩ := engine_view_val hs
    cases Result.ok_injective hv
    simp [nbe.View.nat_zero, hval] at hz

/-- Spine readings and coherent origins certify the generated argument reader. -/
theorem neutralArguments_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeutralArgumentsSpec W names := by
  intro self v rh sp ch es args hv hr ha G Δ key o hi hb ho
  cases hr with
  | neutral hv' hh hs =>
    rw [hv] at hv'
    cases Option.some.inj hv'
    obtain ⟨vs, hes, hargs⟩ := args_in_spec hi.handles hs
      ((hi.handles.part (.neutral hv)).trans ho) (fun k hk => (hb k hk).2) ha
    exact ⟨vs, hes ▸ appArgs_appElims vs, hargs⟩

end Kernel.Proof.Nbe.NeedsBC
