import Layered.Stateful.ModuleImport

/-! # Declaration simulation for inputs with module views -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Sim Layered.Session Layered.Check Layered.Check.ModuleCodec Layered.Terms
open Leap.Host.Transfer (ArcReplyOK)

namespace Layered.Stateful

private theorem lowered_mutual_members {s : parse.Input}
    {defs : List declaration.MutualDefinition} {built : List (env.Decl × U32)}
    {values : List Model.MutualDef} {u p : Bool}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (len : built.length = values.length)
    (lowered : List.Forall₂ (fun d q => MutualRow s u p d q.1 q.2) defs (built.zip values)) :
    ∀ q ∈ built, PackedDeclOK s q.1 ∧ ∃ hints, q.1.kind = .Definition q.2 hints := by
  have nameBound {key nm} (denoted : DenotesName s key nm) : key.val < arenaLen s.env.names := by
    rw [keys.tables.2.2.1]
    cases denoted <;> exact keys.tables.2.1.some_lt ‹_›
  have termBound {key tm} (denoted : DenotesTerm s key tm) : key.val < termLen s.t.scope := by
    cases denoted <;> exact termCell_some_lt terms.store.terms.store.packed ‹_›
  intro q present
  obtain ⟨i, bounded, atQ⟩ := List.mem_iff_getElem.mp present
  have valueBound : i < values.length := len ▸ bounded
  let value := values[i]'valueBound
  have member : (q, value) ∈ built.zip values := by
    refine List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip, lt_min_iff]; exact ⟨bounded, valueBound⟩, ?_⟩
    rw [List.getElem_zip, atQ]
  obtain ⟨raw, _, _, denoted, kind, _, _, _, _⟩ := Model.forall₂_mem_right lowered member
  have valueDenoted : DenotesTerm s q.2 value.value := by
    have denKind := denoted.kind
    rw [kind] at denKind
    exact denKind.1
  refine ⟨⟨⟨nameBound denoted.name, ?_, by rw [kind]; trivial⟩,
    ⟨termBound denoted.type, by rw [kind]; exact termBound valueDenoted⟩,
    fun _ eq => by rw [kind] at eq; cases eq⟩, raw.hints, kind⟩
  intro key found
  obtain ⟨_, _, denoted⟩ := Model.forall₂_mem_left denoted.params found
  exact nameBound denoted

private theorem mutual_declaration_reply_refusal {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    {err : error_ast.Error error.Diagnostic}
    (rep : RepM s k g ctr)
    (fresh : declaration.identical.Input.identical_redeclaration s (.MutualDefinitions defs safety) =
      .ok (.Ok false))
    (call : declareReply reply s (.MutualDefinitions defs safety) = .ok (.Err err, out)) :
    ∃ k' g', ArenasExtend s out ∧
      (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
      (k'.failed = false → k' = k ∧ RepM out k' g' ctr) ∧
      (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed out k' g' ctr) := by
  rcases declareReplyStages call with ⟨_, _, rfl⟩ | ⟨_, _, _, _, verdict, body,
    published, _, _, _, _, dispatched, registered, finish⟩
  · exact unchangedDeclareRefusal rep (.inl rfl)
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  rw [← verdictEq] at dispatched registered returned
  have publishEq : published = body.2.2.1 := by
    simpa only [declareSucceeded, Bool.false_eq_true, false_and, ↓reduceIte] using registered
  rw [publishEq] at returned
  rcases declare_and_then_reply_cases dispatched with ⟨_, _, kept⟩ | inner
  · exact unchangedDeclareRefusal rep (.inr (by rw [returned, kept]; rfl))
  simp only [declareInnerReply, fresh, bind_ok, Bool.false_eq_true, ↓reduceIte] at inner
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases mutual_build_decls arenas inner with ⟨kept, _⟩ | ⟨built, values, u, p, _, _, _, _, len, lowered, install⟩
  · exact unchangedDeclareRefusal rep (.inr (by rw [returned, kept]; rfl))
  have members := lowered_mutual_members arenas.keys arenas.terms len lowered
  obtain ⟨g', grows, failed⟩ := mutual_definitions_refused_repM rep
    (fun p mem => (members p mem).1) (fun p mem => (members p mem).2) install
  rw [returned]
  exact ⟨{ k with failed := true }, g', grows,
    ⟨.mutualDefs [] (safetyOfRaw safety), .declareRefused⟩,
    fun impossible => Bool.noConfusion impossible, fun _ => ⟨rfl, failed⟩⟩

private theorem packed_quotient_row {s : parse.Input} {d : env.Decl} {sig : Model.Signature}
    {tag : String} (arenas : DenotationArenasOK s) (denoted : DenotesSig s d sig)
    (kind : d.kind = .Quot tag)
    (validTag : (quotKindOfStr? tag).isSome) :
    PackedDeclOK s d := by
  have nameBound {key nm} (denoted : DenotesName s key nm) : key.val < arenaLen s.env.names := by
    rw [arenas.keys.tables.2.2.1]
    cases denoted <;> exact arenas.keys.tables.2.1.some_lt ‹_›
  have termBound {key tm} (read : DenotesTerm s key tm) : key.val < termLen s.t.scope := by
    cases read <;> exact termCell_some_lt arenas.terms.store.terms.store.packed ‹_›
  refine ⟨⟨nameBound denoted.1, ?_, by rw [kind]; trivial⟩, ⟨termBound denoted.2.2, by rw [kind]; trivial⟩, ?_⟩
  · intro key found
    obtain ⟨_, _, decoded⟩ := Model.forall₂_mem_left denoted.2.1 found
    exact nameBound decoded
  · intro text eq
    rw [kind] at eq
    cases eq
    exact validTag

private theorem quotient_declaration_inner_stages
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {raw : declaration.Signature} {qk : declaration.QuotientKind} {r : DeclareVerdict}
    (arenas : DenotationArenasOK s)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (call : declareInnerReply reply s (.Quotient raw qk) = .ok (r, out)) :
    (∃ err, r = .Err err ∧ out = s) ∨
    ∃ (d : env.Decl) (sig : Model.Signature) (spelling : Str) (tag : String) (checked : parse.Input),
      DenotesDeclSig s raw sig ∧ DenotesSig s d sig ∧ d.params.val.Nodup ∧
      d.name = raw.name ∧ d.kind = .Quot tag ∧ d.unsafe_ = false ∧ d.«partial» = false ∧ d.identity = none ∧
      declaration.QuotientKind.as_str qk = .ok spelling ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag ∧
      quotient.declare s d spelling = .ok (r, checked) ∧
      (out = match r with | .Ok _ => { checked with count := out.count } | .Err _ => checked) := by
  simp only [declareInnerReply, fresh, bind_ok, Bool.false_eq_true, ↓reduceIte] at call
  obtain ⟨spelling, spelled, call⟩ := bind_eq_ok call
  obtain ⟨tag, tagCall, call⟩ := bind_eq_ok call
  obtain ⟨lowered, loweredCall, call⟩ := bind_eq_ok call
  cases lowered with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨err, rfl, rfl⟩
  | Ok d =>
    obtain ⟨⟨result, checked⟩, ran, call⟩ := bind_eq_ok call
    obtain ⟨sig, rawDenoted, denoted, nd, kind, u, p, id⟩ := into_decl_denotes_of_arenas arenas loweredCall
    have same := DenotesName.inj arenas.keys denoted.1 rawDenoted.1
    unfold parse.Input.finish_package at call
    cases result with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inr ⟨d, sig, spelling, tag, checked, rawDenoted, denoted, nd, same,
        kind, u, p, id, spelled, tagCall, ran, by simp⟩
    | Ok done =>
      cases done
      simp only [lift, bind_ok] at call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inr ⟨d, sig, spelling, tag, checked, rawDenoted, denoted, nd, same,
        kind, u, p, id, spelled, tagCall, ran, by simp⟩

private theorem packed_quotient_name_hit {s : parse.Input} {text : String} {nm : Model.Name} {key : U32}
    (keys : NameKeysOK s.env)
    (plain : plainNameB nm = true)
    (short : text.length ≤ 1000)
    (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
    (chars : text.toList.map Char.toNat = joinBytes nm)
    (hit : nameGet s.env (toStr text) = .ok (some key)) : DenotesName s key nm := by
  obtain ⟨plain, nonempty⟩ := plainName_of plain
  have display := keys.tables.2.2.2.2.2.1 _ _ hit
  have each : ∀ c ∈ text.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  exact display_denotes keys.tables plain nonempty display ((toStr_ascii (lit_fits _ short) each).trans chars)

private theorem packed_str_name_rep {s : parse.Input} {env' : env.Environment}
    {rows : U32 → Option env.Decl} {pre key : U32} {nm : Model.Name} {text : Str} {part : String}
    (packed : RepPacked s rows) (parent : DenotesName s pre nm) (utf : strToUTF8? text = some part)
    (call : s.env.str_name pre text = .ok (key, env')) :
    ArenasExtend s { s with env := env' } ∧ RepPacked { s with env := env' } rows ∧
      DenotesName { s with env := env' } key (.str nm part) := by
  obtain ⟨grows, new⟩ := RegisterInstalledProof.str_name_packed packed ⟨part, utf⟩ call
  have preIn : pre.val < arenaLen s.env.names := by
    rw [packed.keys.keys.tables.2.2.1]
    cases parent <;> exact packed.keys.keys.tables.2.1.some_lt ‹_›
  obtain ⟨_, _, _, atKey, _, _⟩ := str_name_keys packed.keys.keys packed.compactNone preIn ⟨part, utf⟩ call
  exact ⟨grows, new, .str atKey utf (parent.mono grows)⟩

private theorem quotient_builtin_name {s : parse.Input} {env' : env.Environment} {key : U32}
    {rows : U32 → Option env.Decl} {text : String} {nm : Model.Name}
    (packed : RepPacked s rows)
    (literal : (text = "Eq" ∧ nm = `Eq) ∨ (text = "Quot" ∧ nm = `Quot) ∨
      (text = "Quot.mk" ∧ nm = `Quot.mk))
    (call : s.env.name (toStr text) = .ok (key, env')) :
    DecoderNameSteps s.env env' ∧ DenotesName { s with env := env' } key nm := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  change (do
    let answer ← nameGet s.env (toStr text)
    match answer with
    | none => do
      let bytes ← core.str.Str.as_bytes (toStr text)
      env.Environment.name_loop (toStr text) s.env bytes 0#u32 0#usize 0#usize
    | some key => Result.ok (key, s.env)) = _ at call
  obtain ⟨hit, lookup, call⟩ := bind_eq_ok call
  cases hit with
  | some present =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    refine ⟨.refl _, ?_⟩
    rcases literal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact packed_quotient_name_hit packed.keys.keys (by decide) (by decide) (by decide) rfl lookup
  | none =>
    obtain ⟨bytes, asBytes, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    have root : DenotesName s 0#u32 .anonymous := .root packed.keys.keys.tables.2.2.2.1
    have plain (short : text.length ≤ 1000) (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
        (noDots : (text.toList.map Char.toNat).all (fun n => decide (n ≠ 46)) = true)
        (nonempty : text.length > 0) (named : nm = .str .anonymous text) :
        DecoderNameSteps s.env env' ∧ DenotesName { s with env := env' } key nm := by
      have interned := quotient_plain_name_loop short ascii noDots nonempty call
      have utf := quotient_ascii_decode short ascii
      exact ⟨.str (.refl _) (.decoded utf) interned, named.symm ▸ (packed_str_name_rep packed root utf interned).2.2⟩
    rcases literal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact plain (by decide) (by decide) (by decide) (by decide) rfl
    · exact plain (by decide) (by decide) (by decide) (by decide) rfl
    · obtain ⟨parent, middle, quot, mk⟩ := quotient_mk_name_loop call
      have uq := quotient_ascii_decode (s := "Quot") (by decide) (by decide)
      have um := quotient_ascii_decode (s := "mk") (by decide) (by decide)
      obtain ⟨_, prepared, denoted⟩ := packed_str_name_rep packed root uq quot
      exact ⟨.str (.str (.refl _) (.decoded uq) quot) (.decoded um) mk,
        (packed_str_name_rep prepared denoted um mk).2.2⟩

set_option maxHeartbeats 2500000 in
-- Unfolding validation reduces the generated dispatch over all builtin names.
private theorem builtins_validate_quotient_terms {t out : term.Terms}
    {ev : env.Environment} {d : env.Decl} {kind : String} {res : DeclareVerdict}
    (kindEq : d.kind = .Quot kind)
    (call : builtins.validate t ev synthetic.Context.LIVE d = .ok (res, out)) : out = t := by
  unfold builtins.validate at call
  simp only [kindEq] at call
  unwind call
  all_goals cases Result.ok_injective call; rfl

private inductive QuotientNameTrace (s : parse.Input) (key0 : U32) : parse.Input → List U32 → Prop
  | start : QuotientNameTrace s key0 s (List.singleton key0)
  | display {before after : parse.Input} {keys : List U32} {display : U32} :
      QuotientNameTrace s key0 before keys →
      parse.views.Input.display_name before key0 = .ok (display, after) →
      QuotientNameTrace s key0 after keys
  | prerequisite {before after : parse.Input} {keys : List U32} {text : Str} {key : U32} :
      QuotientNameTrace s key0 before keys →
      (text = toStr "Quot" ∨ text = toStr "Quot.mk" ∨ text = toStr "Eq") →
      quotient.prerequisite before text = .ok (key, after) →
      QuotientNameTrace s key0 after (key :: keys)

private inductive QuotientRefusalTrace (s : parse.Input) (d : env.Decl) (tag : Str) :
    parse.Input → Prop
  | names {out : parse.Input} {keys : List U32} :
      QuotientNameTrace s d.name out keys → QuotientRefusalTrace s d tag out
  | checked {atNames out : parse.Input} {keys : List U32} {q mk eq : U32} {res : DeclareVerdict} :
      QuotientNameTrace s d.name atNames keys →
      q ∈ keys → mk ∈ keys → eq ∈ keys →
      quotient.check_primitive atNames d tag q mk (.some eq) = .ok (res, out) →
      QuotientRefusalTrace s d tag out

set_option maxHeartbeats 1500000 in
-- Normalize the generated quotient branches through the insertion call.
private theorem quotient_declare_refusal_trace {s out : parse.Input}
    {d : env.Decl} {tag : Str} {kind : String} {err : error_ast.Error error.Diagnostic}
    (kindEq : d.kind = .Quot kind)
    (call : quotient.declare s d tag = .ok (.Err err, out)) :
    QuotientRefusalTrace s d tag out := by
  unfold quotient.declare at call
  obtain ⟨closed, _, call⟩ := bind_eq_ok call
  cases closed with
  | Err _ =>
    cases Result.ok_injective call
    exact .names .start
  | Ok _ =>
  obtain ⟨primitive, _, call⟩ := bind_eq_ok call
  cases primitive with
  | Err _ =>
    cases Result.ok_injective call
    exact .names .start
  | Ok spelling =>
  simp only [parse.Input.is_root, bind_ok] at call
  obtain ⟨⟨first, display⟩, shown, call⟩ := bind_eq_ok call
  have displayTrace : QuotientNameTrace s d.name first (List.singleton d.name) := by
    unwind shown
    · cases Result.ok_injective shown
      exact .display .start (by assumption)
    · cases Result.ok_injective shown
      exact .start
  simp only [env.Environment.impl.names, bind_ok, lift, alloc.sync.Arc.as_ref] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok, bind_ok] at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .names displayTrace
  · obtain ⟨⟨selected, quot⟩, choose, call⟩ := bind_eq_ok call
    have chosen : ∃ keys, QuotientNameTrace s d.name selected keys ∧ quot ∈ keys := by
      by_cases ty : tag = toStr "type"
      · simp [ty] at choose
        obtain ⟨rfl, rfl⟩ := choose
        exact ⟨_, displayTrace, List.mem_singleton_self _⟩
      · simp [ty] at choose
        obtain ⟨⟨_, _⟩, take, choose⟩ := bind_eq_ok choose
        cases Result.ok_injective choose
        exact ⟨_, .prerequisite displayTrace (.inl rfl) take, List.mem_cons_self⟩
    obtain ⟨keys, namesTrace, family⟩ := chosen
    obtain ⟨⟨mk, atMk⟩, nameMk, call⟩ := bind_eq_ok call
    have mkTrace := namesTrace.prerequisite (.inr (.inl rfl)) nameMk
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact .names mkTrace
    | inl proceed =>
    have same : proceed = atMk := by
      unwind gate
      all_goals cases Result.ok_injective gate <;> rfl
    subst proceed
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact .names mkTrace
    | inl _ =>
    obtain ⟨⟨eq, atEq⟩, nameEq, call⟩ := bind_eq_ok call
    have named := mkTrace.prerequisite (.inr (.inr rfl)) nameEq
    obtain ⟨eqVisible, _, call⟩ := bind_eq_ok call
    cases eqVisible with
    | Err _ =>
      cases Result.ok_injective call
      exact .names named
    | Ok _ =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact .names named
    | inl _ =>
    obtain ⟨⟨result, checked⟩, primitiveCheck, call⟩ := bind_eq_ok call
    have checkedTrace : QuotientRefusalTrace s d tag checked :=
      .checked named (.tail _ (.tail _ family)) (.tail _ List.mem_cons_self) List.mem_cons_self primitiveCheck
    cases result with
    | Err _ =>
      cases Result.ok_injective call
      exact checkedTrace
    | Ok _ =>
    simp only [quotient.member_rule, bind_ok, ↓reduceIte] at call
    obtain ⟨stage, gate, call⟩ := bind_eq_ok call
    cases stage with
    | inr rejected =>
      cases Result.ok_injective call
      unwind gate
      all_goals cases Result.ok_injective gate <;> exact checkedTrace
    | inl ready =>
    have same : ready = checked := by
      unwind gate
      all_goals cases Result.ok_injective gate <;> rfl
    subst ready
    obtain ⟨⟨valid, terms⟩, validate, call⟩ := bind_eq_ok call
    rw [builtins_validate_quotient_terms kindEq validate] at call
    cases valid with
    | Err _ =>
      cases Result.ok_injective call
      exact checkedTrace
    | Ok _ =>
      change checked.insert_decl d = .ok (.Err err, out) at call
      exact (insert_decl_refused call) ▸ checkedTrace

private theorem quotient_prerequisite_repM {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {text : Str} {key : U32}
    (rep : RepM s k g ctr)
    (literal : text = toStr "Quot" ∨ text = toStr "Quot.mk" ∨ text = toStr "Eq")
    (call : quotient.prerequisite s text = .ok (key, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ key.val < arenaLen s'.env.names := by
  unfold quotient.prerequisite at call
  obtain ⟨⟨display, e⟩, interned, call⟩ := bind_eq_ok call
  let next : parse.Input := { s with env := e }
  have decoded : ∃ nm, DecoderNameSteps s.env e ∧ DenotesName next display nm := by
    rcases literal with rfl | rfl | rfl
    · exact ⟨`Quot, quotient_builtin_name rep.packed (.inr (.inl ⟨rfl, rfl⟩)) interned⟩
    · exact ⟨`Quot.mk, quotient_builtin_name rep.packed (.inr (.inr ⟨rfl, rfl⟩)) interned⟩
    · exact ⟨`Eq, quotient_builtin_name rep.packed (.inl ⟨rfl, rfl⟩) interned⟩
  obtain ⟨_, steps, denoted⟩ := decoded
  have ⟨nextRep, growth⟩ :=
    DisplayNameProof.repM_decoder_names_step (s' := next) (k := k) (g := g) (ctr := ctr)
      (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep)
      rfl steps (name_kept interned)
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at nextRep
  have denotedBound : display.val < arenaLen next.env.names := by
    rw [nextRep.packed.keys.keys.tables.2.2.1]
    cases denoted <;> exact nextRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  simp only [parse.Input.is_root, bind_ok] at call
  split at call
  · obtain ⟨_, routed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have mode : if k.failed then RepMFailed next k g ctr else RepM next k g ctr := by
      simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using nextRep
    exact ⟨nextRep, growth, (view_queries_repM_sim mode).1 _ _ routed denotedBound⟩
  · cases Result.ok_injective call
    exact ⟨nextRep, growth, denotedBound⟩

private theorem quotient_name_trace_repM {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {key : U32} {keys : List U32}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (bounded : key.val < arenaLen s.env.names)
    (trace : QuotientNameTrace s key s' keys) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ ∀ h ∈ keys, h.val < arenaLen s'.env.names := by
  have namesGrow {a b : parse.Input} (ra : RepPacked a g.rows) (rb : RepPacked b g.rows)
      (grow : ArenasExtend a b) : arenaLen a.env.names ≤ arenaLen b.env.names := by
    have le := grow.2.1.1.length_le
    rwa [arenaVals_length ra.keys.keys.tables.1, arenaVals_length rb.keys.keys.tables.1] at le
  induction trace with
  | start =>
    exact ⟨rep, .refl _, fun h mem => by simpa only [List.mem_singleton.mp mem] using bounded⟩
  | display _ call ih =>
    obtain ⟨before, prior, bounds⟩ := ih
    obtain ⟨after, grow⟩ := display_name_repM_sim
      (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using before) inv call
    simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at after
    exact ⟨after, prior.trans grow, fun h mem => (bounds h mem).trans_le (namesGrow before.packed after.packed grow)⟩
  | prerequisite _ literal call ih =>
    obtain ⟨before, prior, bounds⟩ := ih
    obtain ⟨after, grow, newBound⟩ := quotient_prerequisite_repM before literal call
    refine ⟨after, prior.trans grow, fun h mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact newBound
    · exact (bounds h mem).trans_le (namesGrow before.packed after.packed grow)

private theorem lowered_quotient_tag {qk : declaration.QuotientKind} {spelling : Str} {tag : String}
    (spelled : declaration.QuotientKind.as_str qk = .ok spelling)
    (converted : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag) :
    quotKindOfStr? tag = some (quotKindOfRaw qk) := by
  cases qk <;> cases Result.ok_injective spelled
  all_goals
    change StdModel.stringOfStr (toStr _) = .ok tag at converted
    rw [stringOfStr_toStr (lit_fits _ (by decide)) converted]
    rfl


private theorem quotient_declaration_reply_refusal {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Signature} {qk : declaration.QuotientKind} {err : error_ast.Error error.Diagnostic}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (call : declareReply reply s (.Quotient raw qk) = .ok (.Err err, out)) :
    ∃ k' g', ArenasExtend s out ∧
      (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
      (k'.failed = false → k' = k ∧ RepM out k' g' ctr) ∧
      (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed out k' g' ctr) := by
  rcases declareReplyStages call with ⟨_, _, rfl⟩ | ⟨_, _, _, _, verdict, body,
    published, _, _, _, _, dispatched, registered, finish⟩
  · exact unchangedDeclareRefusal rep (.inl rfl)
  obtain ⟨verdictEq, returned⟩ := transaction_result_eq finish
  rw [← verdictEq] at dispatched registered returned
  have publishEq : published = body.2.2.1 := by
    simpa only [declareSucceeded, Bool.false_eq_true, false_and, ↓reduceIte] using registered
  rw [publishEq] at returned
  rcases declare_and_then_reply_cases dispatched with ⟨_, _, kept⟩ | inner
  · exact unchangedDeclareRefusal rep (.inr (by rw [returned, kept]; rfl))
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases quotient_declaration_inner_stages arenas fresh inner with ⟨_, _, kept⟩ |
    ⟨row, sig, spelling, tag, checked, _, denoted, _, _, kind, _, _, _, spelled, converted, run, shape⟩
  · exact unchangedDeclareRefusal rep (.inr (by rw [returned, kept]; rfl))
  have valid : (quotKindOfStr? tag).isSome := by rw [lowered_quotient_tag spelled converted]; rfl
  have startBound := (packed_quotient_row arenas denoted kind valid).names.1
  change body.2.2.1 = checked at shape
  rw [returned, shape]
  cases quotient_declare_refusal_trace kind run with
  | names trace =>
    obtain ⟨after, grow, _⟩ := quotient_name_trace_repM rep inv startBound trace
    obtain ⟨k', g', finalGrow, step, live, failed⟩ :=
      unchangedDeclareRefusal (blake3 := blake3) after (.inr rfl)
    exact ⟨k', g', grow.trans finalGrow, step, live, failed⟩
  | checked trace qMem mkMem eqMem primitive =>
    obtain ⟨before, grow, bounds⟩ := quotient_name_trace_repM rep inv startBound trace
    have rowOK := packed_quotient_row
      ⟨before.packed.keys.keys, before.packed.terms.phys, before.packed.termNames⟩
      (denoted.mono grow) kind valid
    obtain ⟨checkGrow, failed⟩ := quotient_primitive_poisoned_repM before rowOK
      (bounds _ qMem) (bounds _ mkMem) (bounds _ eqMem) primitive
    exact ⟨{ k with failed := true }, g, grow.trans checkGrow,
      ⟨.quotient sig (quotKindOfRaw qk), .declareRefused⟩,
      fun impossible => Bool.noConfusion impossible, fun _ => ⟨rfl, failed⟩⟩

/-- Lifted body-level `declareReply` simulation under `RepM`:
- on `.Ok ()`, steps `KM.Step.declareIdentical`, `declareNow`, or `declareDeferred` (establishing
  `Model.DeclareViewOK` against `k.view` and recording `owner := k.view.map (·.module)` in
  `views.owners` and `views.installed_blocks`), preserving `RepM` and `QuotEqNameM6` (which allows
  copy-named quotients and `IsEqName` equality resolution on an import root, while keeping exact
  `` `Eq `` on non-root inputs);
- on `.Err _`, handles both normal `transaction_result` refusal (`KM.Step.declareRefused` →
  `RepMFailed`) and import-root `root_declaration` early refusal (`KM.Step.sessionRefusedBefore`
  leaving `s'` unpoisoned and `RepM s' k g ctr` intact). -/
theorem declare_repM_body_sim {blake3 : List UInt8 → Model.Digest}
    {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  rcases declareReplyDispatch hcall with ⟨_, rfl, refused⟩ | ⟨rfl, identical⟩ | fresh
  · obtain ⟨k', g', growth, stepped, live, failed⟩ := unchangedDeclareRefusal (blake3 := blake3) hrep refused
    exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
  · obtain ⟨d, decoded, stepped, growth, route, post⟩ := declare_identical_repM_sim hrep hcall identical
    exact ⟨k, g, growth, fun _ => ⟨d, decoded, hquot, route, stepped, post⟩, fun _ impossible => by cases impossible⟩
  · by_cases flagged : FlaggedSingle raw
    · cases r with
      | Err err =>
        obtain ⟨k', g', growth, stepped, live, failed⟩ :=
          declare_reply_refusal_of_spOnly (blake3 := blake3) hrep
            (fun _ => flagged_declaration_inner_refusal
              ⟨hrep.packed.keys.keys, hrep.packed.terms.phys, hrep.packed.termNames⟩ flagged fresh) hcall
        exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
      | Ok answer =>
        cases answer
        obtain ⟨k', g', d, denotes, stepped, growth, quot, routes, post⟩ :=
          flagged_declaration_reply_success hrep hinv hquot flagged fresh hcall
        exact ⟨k', g', growth, fun _ => ⟨d, denotes, quot, routes, stepped, post⟩,
          fun _ impossible => by cases impossible⟩
    · by_cases mutualDecl : ∃ defs safety, raw = .MutualDefinitions defs safety
      · obtain ⟨defs, safety, rfl⟩ := mutualDecl
        cases r with
        | Err err =>
          obtain ⟨k', g', growth, stepped, live, failed⟩ :=
            mutual_declaration_reply_refusal (blake3 := blake3) hrep fresh hcall
          exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
        | Ok u =>
          cases u
          cases safety with
          | Safe =>
            obtain ⟨_, impossible, _⟩ := safe_mutual_declaration_reply_refusal fresh hcall
            cases impossible
          | Unsafe | Partial => sorry
      · by_cases quotDecl : ∃ sig kind, raw = .Quotient sig kind
        · obtain ⟨sig, kind, rfl⟩ := quotDecl
          cases r with
          | Err err =>
            obtain ⟨k', g', growth, stepped, live, failed⟩ :=
              quotient_declaration_reply_refusal (blake3 := blake3) hrep hinv fresh hcall
            exact ⟨k', g', growth, (fun impossible => by cases impossible), fun _ _ => ⟨stepped, live, failed⟩⟩
          | Ok _ => sorry
        · sorry


/-- Source-level corollary of `declare_repM_body_sim` at `deviceReply`. -/
theorem declare_repM_sim {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquot : QuotEqNameM6 k)
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧
          EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) :=
  declare_repM_body_sim hrep hinv hquot deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

end Layered.Stateful
