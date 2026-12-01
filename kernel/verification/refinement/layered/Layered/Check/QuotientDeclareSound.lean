import Layered.Check.EnvOKSteps

/-!
# Declaring a Quotient Primitive Is Sound

An accepted `quotient::declare` (`quotient.rs:16-96`) installs a safe primitive whose type, in the
input's term store, is the canonical quotient signature for its kind, and the environment invariant
holds of the new environment. In every world matching the engine that checked the type, given the
store invariant of the input's checking store, the type infers to a sort.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem quotient_name_of {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.quotient_name x = ok true := by
  unfold builtins.quotient_name
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;> simp

private theorem take_terms {t t' d : term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault t = ok (t', d)) : t' = t := by
  unfold core.mem.take at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

private theorem take_store {s s' d : nbe.Store}
    (h : core.mem.take nbe.Store.Insts.CoreDefaultDefault s = ok (s', d)) : s' = s := by
  unfold core.mem.take at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- `Checker::new` over a term store and environment, without overlays. -/
private theorem checker_new_fields {t : term.Terms} {ev : env.Environment} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new t ev synthetic.Context.LIVE s params = ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = synthetic.Context.LIVE ∧
      KnownOK ev synthetic.Context.LIVE ck.en.known ∧ ck.en.nodes.val = [] ∧ ck.en.«meta».val = [] ∧
      ck.en.locals.val = [] := by
  unfold check.Checker.new check.Checker.with_safety at h
  obtain ⟨s1, _, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ht, hev, hctx, hkn, hn, hm, hl⟩ := engine_new_fields hen
  exact ⟨ht, hev, hctx, knownOK_live hkn, hn, hm, hl⟩

theorem quotient_declare_sound {inp inp' : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hk : d.kind = .Quot k)
    (hnw : InMemoryArenaWF inp.env.names)
    (h : quotient.declare inp d kind = ok (.Ok (), inp')) :
    (∃ quot mk eq u v : U32, RawTermDenotes (arenaCell inp.t.scope.nodes) d.ty (quotSigRaw kind quot mk eq u v)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      ∃ (e3 : env.Environment) (ck6 : check.Checker),
        DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
        EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
        ck6.en.env = e3 ∧ ck6.en.context = synthetic.Context.LIVE ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
        NodeOverlayOK ck6.en ∧ MetaOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes ∧
        ∀ (W : World) (G : Ghost),
        StoreInv W G inp.checks e3 → PinD2StringFallback W → WorldMatches W ck6.en →
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = d.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u')) := by
  unfold quotient.declare at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h1)).1
  | Ok _ =>
  have hclosed := check_closed_ok hok hr0
  dsimp only at h1
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  obtain ⟨sk, hsk, h3⟩ := bind_eq_ok h2
  have hexp : ∀ expected, sk = Sum.inl expected →
      expected = toStr "Quot" ∨ expected = toStr "Quot.mk" ∨ expected = toStr "Quot.lift" ∨
        expected = toStr "Quot.ind" := by
    intro expected hs
    subst hs
    split at hsk
    · cases Result.ok_injective hsk; exact .inl rfl
    · obtain ⟨b1, _, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk; exact .inr (.inl rfl)
      · obtain ⟨b2, _, hsk⟩ := bind_eq_ok hsk
        split at hsk
        · cases Result.ok_injective hsk; exact .inr (.inr (.inl rfl))
        · obtain ⟨b3, _, hsk⟩ := bind_eq_ok hsk
          split at hsk
          · cases Result.ok_injective hsk; exact .inr (.inr (.inr rfl))
          · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
            cases Result.ok_injective hsk
  cases sk with
  | inr p =>
    exfalso
    have : p.1 ≠ .Ok () := by
      split at hsk
      · cases Result.ok_injective hsk
      · obtain ⟨b1, _, hsk⟩ := bind_eq_ok hsk
        split at hsk
        · cases Result.ok_injective hsk
        · obtain ⟨b2, _, hsk⟩ := bind_eq_ok hsk
          split at hsk
          · cases Result.ok_injective hsk
          · obtain ⟨b3, _, hsk⟩ := bind_eq_ok hsk
            split at hsk
            · cases Result.ok_injective hsk
            · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
              cases Result.ok_injective hsk
              exact fun h => by cases h
    exact this (Prod.mk.inj (Result.ok_injective h3)).1
  | inl expected =>
  have hexp := hexp expected rfl
  dsimp only at h3
  obtain ⟨names, hnames, h4⟩ := bind_eq_ok h3
  simp only [lift, bind_ok] at h4
  obtain ⟨nm, hnm, h5⟩ := bind_eq_ok h4
  obtain ⟨bn, hbn, h6⟩ := bind_eq_ok h5
  cases bn
  swap
  · simp only [↓reduceIte] at h6
    obtain ⟨_, _, h6⟩ := bind_eq_ok h6
    cases (Prod.mk.inj (Result.ok_injective h6)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at h6
  have hnmEq : nm = expected := by
    simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, alloc.sync.Arc.as_ref,
      Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok] at hbn
    have h' := Result.ok_injective hbn
    simp only [decide_not, Bool.not_eq_false'] at h'
    exact of_decide_eq_true h'
  have hq : builtins.quotient_name nm = ok true := quotient_name_of (hnmEq ▸ hexp)
  unfold env.Environment.impl.names at hnames
  cases Result.ok_injective hnames
  have hnmCell := arena_index_cell hnw hnm
  obtain ⟨b2, hb2, h7⟩ := bind_eq_ok h6
  obtain ⟨count, hcount, h8⟩ := bind_eq_ok h7
  split at h8
  · obtain ⟨_, _, h8⟩ := bind_eq_ok h8
    cases (Prod.mk.inj (Result.ok_injective h8)).1
  obtain ⟨i2, hi2, h9⟩ := bind_eq_ok h8
  obtain ⟨⟨u, tA⟩, hu, h10⟩ := bind_eq_ok h9
  obtain ⟨tA1, hokA, hwA, hiA, hxA, _⟩ := terms_level_ok hok hlw hinst hu
  obtain ⟨⟨t1, v⟩, hv, h11⟩ := bind_eq_ok h10
  have hT1 : t1 = { t1 with u := t1.u } ∧ t1.scope = inp.t.scope ∧ StoreOK t1.u.levels t1.scope ∧
      LevelArenaWF t1.u.levels ∧ InstOK t1 ∧ ArenaExtends inp.t.u.levels t1.u.levels := by
    split at hv
    · obtain ⟨i3, _, hv⟩ := bind_eq_ok hv
      obtain ⟨⟨v1, t2⟩, hv1, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv
      obtain ⟨tB, hokB, hwB, hiB, hxB, _⟩ := terms_level_ok hokA hwA hiA hv1
      refine ⟨rfl, ?_, hokB, hwB, hiB, hxA.trans hxB⟩
      rw [tB, tA1]
    · cases Result.ok_injective hv
      exact ⟨rfl, by rw [tA1], hokA, hwA, hiA, hxA⟩
  obtain ⟨-, hscope1, hok1, hw1, hi1, hx1⟩ := hT1
  obtain ⟨⟨quot, eA⟩, hquot, h12⟩ := bind_eq_ok h11
  obtain ⟨⟨mk, eB⟩, hmk, h13⟩ := bind_eq_ok h12
  obtain ⟨b3, hb3, h14⟩ := bind_eq_ok h13
  obtain ⟨s2, hs2, h15⟩ := bind_eq_ok h14
  have hs2' : s2 = Sum.inl eB ∨ ∃ e x, s2 = Sum.inr (core.result.Result.Err e, x) := by
    split at hs2
    · obtain ⟨r1, _, hs2⟩ := bind_eq_ok hs2
      cases r1 with
      | Err e => cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
      | Ok val =>
        obtain ⟨⟨d1, b4⟩, _, hs2⟩ := bind_eq_ok hs2
        change (if b4 = true then _ else _) = ok s2 at hs2
        split at hs2
        · split at hs2
          · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
          · split at hs2
            · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
            · cases Result.ok_injective hs2; exact .inl rfl
        · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2; exact .inr ⟨_, _, rfl⟩
    · cases Result.ok_injective hs2; exact .inl rfl
  rcases hs2' with rfl | ⟨e, x, rfl⟩
  swap
  · cases (Prod.mk.inj (Result.ok_injective h15)).1
  dsimp only at h15
  obtain ⟨b4, hb4, h16⟩ := bind_eq_ok h15
  obtain ⟨s3, hs3, h17⟩ := bind_eq_ok h16
  have hs3' : s3 = Sum.inl () ∨ ∃ e x, s3 = Sum.inr (core.result.Result.Err e, x) := by
    split at hs3
    · obtain ⟨r1, _, hs3⟩ := bind_eq_ok hs3
      cases r1 with
      | Err e => cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
      | Ok val =>
        obtain ⟨⟨d1, b5⟩, _, hs3⟩ := bind_eq_ok hs3
        change (if b5 = true then _ else _) = ok s3 at hs3
        split at hs3
        · split at hs3
          · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
            cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
          · split at hs3
            · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
            · cases Result.ok_injective hs3; exact .inl rfl
        · obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; exact .inr ⟨_, _, rfl⟩
    · cases Result.ok_injective hs3; exact .inl rfl
  rcases hs3' with rfl | ⟨e, x, rfl⟩
  swap
  · cases (Prod.mk.inj (Result.ok_injective h17)).1
  dsimp only at h17
  obtain ⟨⟨eq, e3⟩, heq, h18⟩ := bind_eq_ok h17
  have hE3 : EnvOK inp.t e3 synthetic.Context.LIVE rows := ((hE.name hquot).name hmk).name heq
  have hK3 : NamesKeep inp.env e3 := ((name_keep hquot).trans (name_keep hmk)).trans (name_keep heq)
  obtain ⟨hnw3, hnx3⟩ := hK3 hnw
  obtain ⟨r1, _, h19⟩ := bind_eq_ok h18
  cases r1 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h19)).1
  | Ok _ =>
  try dsimp only at h19
  obtain ⟨r2, hr2, h20⟩ := bind_eq_ok h19
  cases r2 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h20)).1
  | Ok val =>
  try dsimp only at h20
  generalize hvk : val.kind = vk at h20
  cases vk with
  | Inductive i3 i4 ctors rec refl nst all res idx =>
    try dsimp only at h20
    split at h20
    case h_2 => obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    split at h20
    case h_2 => obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    split at h20
    · obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    split at h20
    · obtain ⟨_, _, h20⟩ := bind_eq_ok h20; cases (Prod.mk.inj (Result.ok_injective h20)).1
    obtain ⟨i7, _, h21⟩ := bind_eq_ok h20
    obtain ⟨r3, _, h22⟩ := bind_eq_ok h21
    cases r3 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h22)).1
    | Ok _ =>
    try dsimp only at h22
    obtain ⟨r4, hr4, h23⟩ := bind_eq_ok h22
    cases r4 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h23)).1
    | Ok val1 =>
    try dsimp only at h23
    obtain ⟨i8, _, h24⟩ := bind_eq_ok h23
    obtain ⟨⟨eu, t2⟩, heu, h25⟩ := bind_eq_ok h24
    obtain ⟨ht2, hok2, hw2, hi2, hx2, hcell2⟩ := terms_level_ok hok1 hw1 hi1 heu
    obtain ⟨⟨t3, _⟩, ht3, h26⟩ := bind_eq_ok h25
    obtain ⟨⟨s4, _⟩, hs4, h27⟩ := bind_eq_ok h26
    obtain ⟨v1, _, h28⟩ := bind_eq_ok h27
    obtain ⟨eqck, heqck, h29⟩ := bind_eq_ok h28
    obtain ⟨⟨r5, eqck1⟩, hce, h30⟩ := bind_eq_ok h29
    obtain ⟨⟨t4, s5⟩, hip1, h31⟩ := bind_eq_ok h30
    cases r5 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h31)).1
    | Ok _ =>
    try dsimp only at h31
    obtain ⟨⟨t5, _⟩, ht5, h32⟩ := bind_eq_ok h31
    obtain ⟨⟨s6, _⟩, hs6, h33⟩ := bind_eq_ok h32
    obtain ⟨v2, hv2, h34⟩ := bind_eq_ok h33
    obtain ⟨ck, hck, h35⟩ := bind_eq_ok h34
    obtain ⟨⟨r6, ck1⟩, hcqt, h36⟩ := bind_eq_ok h35
    obtain ⟨⟨t6, s7⟩, hip2, h37⟩ := bind_eq_ok h36
    cases r6 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h37)).1
    | Ok _ =>
    try dsimp only at h37
    obtain ⟨⟨r7, t7⟩, hval, h38⟩ := bind_eq_ok h37
    cases r7 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h38)).1
    | Ok _ =>
    obtain ⟨⟨r8, e4⟩, hins, h39⟩ := bind_eq_ok h38
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h39)
    -- the two checkers
    cases take_terms ht3
    cases take_store hs4
    obtain ⟨hckt0, -, -, -, -, -, -⟩ := checker_new_fields heqck
    have hrow : ∀ {n : U32} {dd : env.Decl}, env.Environment.get e3 n = ok (.Ok dd) → rows n = some dd :=
      fun hg => (env_get_rows hE3.table _ _).mp hg
    have hsc2 : t2.scope = inp.t.scope := by rw [ht2]; exact hscope1
    have hraw : ∀ {n : U32} {dd : env.Decl}, env.Environment.get e3 n = ok (.Ok dd) →
        ∃ raw, RawTermDenotes (arenaCell eqck.en.t.scope.nodes) dd.ty raw := fun hg => by
      obtain ⟨raw, hr, _⟩ := hE3.tyClosed _ _ (hrow hg)
      exact ⟨raw, by rw [hckt0, hsc2]; exact hr⟩
    obtain ⟨TI, hTI⟩ := hraw hr2
    obtain ⟨TC, hTC⟩ := hraw hr4
    unfold check.Checker.into_parts nbe.Engine.into_parts at hip1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hip1)
    obtain ⟨-, -, hgE, hxN, hxL, hokE, hwE, hiE⟩ := check_eq_sound (hckt0 ▸ hok2) (hckt0 ▸ hw2) (hckt0 ▸ hi2) hTI hTC
      (by rw [hckt0]; exact LvlEval.param hcell2) hce
    cases take_terms ht5
    cases take_store hs6
    obtain ⟨hckt, hcke, hckc, hckk, hckn, hckm, -⟩ := checker_new_fields hck
    obtain ⟨T, hT, hT0⟩ := hclosed
    have hTck : RawTermDenotes (arenaCell ck.en.t.scope.nodes) d.ty T := by
      rw [hckt]
      exact hT.mono (fun i x hc => hxN i x (by rw [hckt0, hsc2]; exact hc))
    obtain ⟨hTsig, ck6, l6, hg6, hne6, hx6, hs6, hok6, hT6, hinf⟩ := check_quotient_type_sig (hckt ▸ hokE) hTck hcqt
    -- validate
    have hnmCell3 : arenaCell e3.names d.name.val = some nm := by
      rw [cast_usize_val] at hnmCell; exact hnx3 _ _ hnmCell
    have hsafe := validate_quotient_safe (arena_index_of_cell hnw3 (by rw [cast_usize_val]; exact hnmCell3))
      hq hval
    obtain ⟨t6', lv, lb, xs, hck6, _⟩ := hg6
    subst hck6
    have hu6 : t6'.u = eqck1.en.t.u := by
      have := congrArg term.Terms.u hs6
      simpa [hckt] using this
    have hw6 : LevelArenaWF t6'.u.levels := by rw [hu6]; exact hwE
    have hNodes : ArenaExtends inp.t.scope.nodes t6'.scope.nodes := fun i x hc =>
      hx6 i x (by rw [hckt]; exact hxN i x (by rw [hckt0, hsc2]; exact hc))
    have hLev : ArenaExtends inp.t.u.levels t6'.u.levels := fun i x hc => by
      rw [hu6]; exact hxL i x (by rw [hckt0]; exact hx2 i x (hx1 i x hc))
    have hnb : NodeOverlayOK { ck with en := { ck.en with t := t6', locals := lv, local_binders := lb } }.en :=
      fun k x hx => by simp [hckn] at hx
    have hmb : MetaOverlayOK { ck with en := { ck.en with t := t6', locals := lv, local_binders := lb } }.en :=
      fun k x hx => by simp [hckm] at hx
    refine ⟨⟨quot, mk, eq, u, v, hTsig ▸ hT⟩, hsafe.1, hsafe.2,
      hE3.insert_quot hins hk ⟨T, hT, hT0⟩ hsafe (arenaCell_some_lt hnw3 hnmCell3), e3,
      { ck with en := { ck.en with t := t6', locals := lv, local_binders := lb } },
      ((name_kept hquot).trans (name_kept hmk)).trans (name_kept heq),
      ((name_grow hquot).trans (name_grow hmk)).trans (name_grow heq), hK3,
      hE3.grow hNodes hlw.mem hw6.mem hLev, hckk, hcke, hckc, hok6, hw6, hnb, hmb, hne6, hNodes, ?_⟩
    intro W G hstore hPinD2 hw
    obtain ⟨G1, Δ1, -, hstore1, -⟩ := checker_with_safety_grown_inv hstore heqck
    have hs5 : eqck1.en.s = eqck.en.s := by obtain ⟨_, _, _, _, rfl, _⟩ := hgE; rfl
    obtain ⟨G2, Δ2, hgrown, -, -, hdep2, hpar2, huns2, hpart2, hloc2, -⟩ :=
      checker_with_safety_grown_inv (hs5 ▸ hstore1) hck
    have hnf := not_hasFree_of_matches hw hok6.terms.nodesWF hnb ⟨T, hT6, hT0⟩
    obtain ⟨_, _, _, _, -, τ, u', Δ0, hl0, hdep0, hpar0, -, huns0, hpart0, hd1, hd2⟩ :=
      infer_sort_closed_sound W hPinD2 (hgrown t6' lv lb hw) hnf hinf
    have hv2' : v2.val = d.params.val := by
      have := vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) d.params
      rw [this] at hv2
      cases Result.ok_injective hv2
      rfl
    exact ⟨τ, u', Δ0, hl0, hdep0.trans hdep2, hpar0.trans (hpar2.trans hv2'), huns0.trans huns2,
      hpart0.trans hpart2, hd1, hd2⟩
  | _ =>
    obtain ⟨_, _, h20⟩ := bind_eq_ok h20
    cases (Prod.mk.inj (Result.ok_injective h20)).1

#print axioms quotient_declare_sound

end Layered.Check
