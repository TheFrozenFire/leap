import Layered.Check.InductiveEndToEnd
import Layered.Check.VerifyRecsOk
import Layered.Check.NdjsonInductive
import Layered.Check.ValidateAllDeps

/-!
# Admitting an Inductive Block with Supplied Recursors (`inductive.rs:474-482`, `inductive.rs:559-602`)

An NDJSON inductive record runs `check_block` with the recursors the stream supplies. The block's front and
the generation are those of a block with generated recursors (`generate_nested_export`); `verify_recs` then
writes the certified supplied recursors over the generated ones and removes the omitted ones, and the
metadata rows and `validate_all` finish the block.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The cached heads of an initial store name opaque rows, so the store invariant survives a change of rows
that keeps every opaque row. -/
theorem storeInv_of_opaque_rows {t t' : term.Terms} {ev ev' : env.Environment} {ck : nbe.Store}
    {R R' : U32 → Option env.Decl} (hst : ∀ W', NativeOK W' ⟨ck, ev⟩ → StoreInv W' Ghost.init ck ev)
    (hE : EnvOK t ev synthetic.Context.LIVE R) (hE' : EnvOK t' ev' synthetic.Context.LIVE R')
    (hkeep : ∀ n d, R n = some d → classOf (some (declInfo d)) = .Opaque → R' n = some d) :
    ∀ W', NativeOK W' ⟨ck, ev'⟩ → StoreInv W' Ghost.init ck ev' := by
  intro W' hN
  have hbase := hst W' hN
  refine hbase.transport hbase.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h)
    hbase.cache.scopes hbase.scopesValid hbase.scopesBound hbase.lastScopeValid (hnat := hN)
    (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls4, hcont4⟩ := hh k v n ls hpack hhas
  have hcOp : c = .Opaque := by
    let dDef : DeclInfo := ⟨[], 0#u32, .Definition 0#u32 .Opaque, false, false⟩
    let dRec : DeclInfo :=
      ⟨[], 0#u32, .Recursor 0#usize 0#usize 0#usize 0#usize (alloc.vec.Vec.new _) false 0#u32, false, false⟩
    let Wdef : Layered.Nbe.World := { W' with decl := fun _ => some dDef }
    let Wrec : Layered.Nbe.World := { W' with decl := fun _ => some dRec }
    have h1 := (hst Wdef hN).valsClass v _ _ n ls c hslot rfl
    have h2 := (hst Wrec hN).valsClass v _ _ n ls c hslot rfl
    have hc1 : Wdef.cls n = .Definition := rfl
    have hc2 : Wrec.cls n = .Recursor := rfl
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [hc1] at h1; rw [hc2] at h2; rw [h1] at h2; cases h2
      · exact h2
    · exact h1
  subst hcOp
  have ⟨d4, hr4⟩ : ∃ d4, R n = some d4 := by
    have hsome : (R n).isSome = true := (contains_decl_rows hE.table hcont4).mp rfl
    cases hr : R n with
    | none => rw [hr] at hsome; simp at hsome
    | some d4 => exact ⟨d4, rfl⟩
  have hCls4Eq : classOf ((R n).map declInfo) = .Opaque := by
    let vw0 : nbe.View :=
      ⟨t, ck, alloc.vec.Vec.deref (alloc.vec.Vec.new _),
        alloc.vec.Vec.deref (alloc.vec.Vec.new _), ev, synthetic.Context.LIVE, emptyKnown⟩
    exact (view_class_rows_env hE.table (vw := vw0) rfl (hcls4 vw0 rfl)).symm
  rw [hr4] at hCls4Eq
  have hrFin : R' n = some d4 := hkeep n d4 hr4 hCls4Eq
  refine ⟨.Opaque, hslot, ?_, ?_⟩
  · intro vw hvw
    obtain ⟨c', hc'⟩ := view_class_total hE' (vw := vw) hvw n
    have hcEq := view_class_rows_env hE'.table hvw hc'
    change c' = classOf ((R' n).map declInfo) at hcEq
    rw [hrFin] at hcEq
    rw [hcEq, hCls4Eq] at hc'
    exact hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hE'.table n
    have hiff := contains_decl_rows hE'.table hb
    change b = true ↔ (R' n).isSome at hiff
    rw [hrFin] at hiff
    have hbt : b = true := by simpa using hiff
    rwa [hbt] at hb

#print axioms storeInv_of_opaque_rows

/-- The end of a block with supplied recursors (`inductive.rs:593-602`): once the omitted recursors are
removed and the metadata rows written, `validate_all` checks the dependencies of every name of the block
against an environment that lacks the omitted names, so no type and no rule right-hand side of a block row
mentions an omitted recursor. -/
theorem export_validate_avoid (hbv : BuiltinsValidateFrame) {input input5 input6 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {R0 R5 : U32 → Option env.Decl} {omitted : List U32}
    (hdc : DepClosed input) (hokI : StoreOK input.t.u.levels input.t.scope) (hrowsI : EnvRows input.env R0)
    (hd5 : DepFields input5 input) (hxN5 : ArenaExtends input.t.scope.nodes input5.t.scope.nodes)
    (hok5 : StoreOK input5.t.u.levels input5.t.scope) (hlw5 : LevelArenaWF input5.t.u.levels)
    (hinst5 : InstOK input5.t) (hE5 : EnvOK input5.t input5.env synthetic.Context.LIVE R5)
    (hres5 : res.val < arenaLen input5.t.u.levels) (hfs5 : ∀ i ∈ inds.val, DeclFacts input5.t input5.env i.d)
    (hR0 : ∀ n d, R0 n = some d → ∃ d', R5 n = some d')
    (hom5 : ∀ n ∈ omitted, R5 n = none) (hindom : ∀ i ∈ inds.val, i.d.name ∉ omitted)
    (hmeta : inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input6)
    (hval : inductive.validate_all input6 used = Result.ok (.Ok (), out)) :
    ∀ n, SetMem used n → ∀ d, env.Environment.get out.env n = Result.ok (.Ok d) →
      (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omitted := by
  obtain ⟨hinp6, -, -, -, -, dsm, hdsm, hE6⟩ := install_inductive_metadata_ok hmeta hE5 hres5
    (fun i hi => hfs5 i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hdsm
  have ht6 : input6.t = input5.t := by rw [hinp6]
  have hd6 : DepFields input6 input := by rw [hinp6]; exact hd5
  obtain ⟨hev, -, hch, -⟩ := validate_all_safe hval hE6.table hE6.namesWF
  obtain ⟨-, -, -, hxNv, -⟩ := hch.grow hbv (by rw [ht6]; exact hok5) (by rw [ht6]; exact hlw5)
    (by rw [ht6]; exact hinst5)
  have hdc6 : DepClosed input6 :=
    DepClosed.grow hdc hokI (by rw [ht6]; exact hxN5)
      (fun n hn => declared_of_rows hE6.table hd6.1 hn
        (foldl_update_isSome (·.name) (fun x => x) dsm (let ⟨d, hd⟩ := declared_rows hrowsI hn; hR0 n d hd)))
      hd6.2.1 hd6.2.2.2 hd6.2.2.1
  have hdeps := validate_all_deps hbv hval hE6.table (by rw [ht6]; exact hok5) (by rw [ht6]; exact hlw5)
    (by rw [ht6]; exact hinst5) hdc6
  have hnotom : ∀ c, Declared input6 c → c ∉ omitted := by
    intro c hc hcm
    obtain ⟨d, hd⟩ := declared_rows hE6.table hc
    rcases foldl_update_mem_or (·.name) (fun x => x) dsm R5 c d hd with ⟨x, hx, hxn, -⟩ | ⟨hr5, -⟩
    · obtain ⟨ik, hik, ident, hxe⟩ := forall₂_left_exists hdsm.flip _ hx
      subst hxe
      rw [← hxn] at hcm
      exact hindom ik.1 (List.of_mem_zip hik).1 hcm
    · rw [hom5 c hcm] at hr5
      cases hr5
  intro n hn d hd
  have hRm := (env_get_rows hE6.table n d).mp (by rw [← hev]; exact hd)
  obtain ⟨hty, hrules⟩ := hdeps n hn d hRm
  refine ⟨fun raw hr c hc => ?_, fun np ni nm nmin rules k ind hk r hr raw hraw c hc => ?_⟩
  · obtain ⟨raw6, hr6, -⟩ := hE6.tyClosed n d hRm
    have hx6 : ArenaExtends input5.t.scope.nodes out.t.scope.nodes := by rw [← ht6]; exact hxNv
    cases RawTermDenotes.functional (hr6.mono hx6) hr
    exact hnotom c (hty c (by rw [ht6]; exact constReach_of_constIn hr6 hc))
  · obtain ⟨raw6, hr6, -⟩ := hE6.rhsClosed n d np ni nm nmin rules k ind r hRm hk hr
    have hx6 : ArenaExtends input5.t.scope.nodes out.t.scope.nodes := by rw [← ht6]; exact hxNv
    cases RawTermDenotes.functional (hr6.mono hx6) hraw
    exact hnotom c (hrules np ni nm nmin rules k ind hk r hr c (by rw [ht6]; exact constReach_of_constIn hr6 hc))

#print axioms export_validate_avoid

theorem withInduct_eq_recursor {k g : env.Kind} {np ni nm nmin : Usize} {rules : alloc.vec.Vec env.Rule} {kk : Bool}
    {ind : U32} (h : withInduct k g = .Recursor np ni nm nmin rules kk ind) :
    ∃ ind', k = .Recursor np ni nm nmin rules kk ind' := by
  unfold withInduct at h
  split at h
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := env.Kind.Recursor.inj h
    exact ⟨_, rfl⟩
  · exact ⟨_, h⟩

theorem DepFields.marksBelow {a b : parse.Input} {N : Nat} (hd : DepFields a b) (h : MarksBelow b N) :
    MarksBelow a N := fun u hu => h u (by
  unfold DepMarked at hu ⊢
  rw [hd.2.1, hd.2.2.1, hd.2.2.2] at hu
  exact hu)

/-- The tail of `check_block` with supplied recursors (`inductive.rs:593-602`), from the generation's
output `out4`: `verify_recs` writes the certified supplied recursors over the generated ones and removes the
omitted ones, the metadata rows replace the formers' and `validate_all` revisits the block. The output
satisfies every physical invariant over the rows with the supplied recursors written, the omitted removed
and the metadata written. -/
theorem export_tail_ok (hbv : BuiltinsValidateFrame) {rows : U32 → Option env.Decl}
    {input out4 input5 input6 out : parse.Input} {inds : alloc.vec.Vec inductive.Ind}
    {ctors : alloc.vec.Vec inductive.Ctor} {recs : alloc.vec.Vec inductive.Rec} {hnames : Slice U32}
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {i0 : inductive.Ind} {ds : List env.Decl} {names : alloc.vec.Vec U32}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hntI : NameTablesOK input.env)
    (hcl : ∀ rc ∈ recs.val, TermClosed input.t rc.d.ty ∧
      ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ rule ∈ rules.val, TermClosed input.t rule.rhs)
    (hrfs : ∀ r ∈ recs.val, DeclFacts input.t input.env r.d)
    (hok4 : StoreOK out4.t.u.levels out4.t.scope) (hlw4 : LevelArenaWF out4.t.u.levels) (hinst4 : InstOK out4.t)
    (hresLt : res.val < arenaLen out4.t.u.levels)
    (hxN4 : ArenaExtends input.t.scope.nodes out4.t.scope.nodes)
    (hxNm4 : ArenaExtends input.env.names out4.env.names) (hnt4 : NameTablesOK out4.env)
    (hst4 : ∀ W', NativeOK W' ⟨out4.checks, out4.env⟩ → StoreInv W' Ghost.init out4.checks out4.env)
    (hds : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hDeclRec : ∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hRow4 : ∀ d ∈ decls.val, RowOK out4.t out4.env d)
    (hindF4 : ∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d)
    (hE4 : EnvOK out4.t out4.env synthetic.Context.LIVE
      (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))
    (hdcI : DepClosed input) (hokI : StoreOK input.t.u.levels input.t.scope) (hrowsI : EnvRows input.env rows)
    (hd4 : DepFields out4 input) (hfresh : ∀ d ∈ decls.val, rows d.name = none)
    (hdi : ∀ d ∈ decls.val, ∀ i ∈ inds.val, d.name ≠ i.d.name)
    (hvr : inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls) hnames =
      Result.ok (.Ok (), input5))
    (hmeta : inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input6)
    (hval : inductive.validate_all input6 used = Result.ok (.Ok (), out))
    (hcI : ∀ i ∈ inds.val, TermClosed input.t i.d.ty) (hcC : ∀ c ∈ ctors.val, TermClosed input.t c.d.ty)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows) :
    ∃ (dsSup dsMeta : List env.Decl),
      List.Forall₂ (SuppliedRow decls.val) recs.val dsSup ∧
      List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) dsMeta ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧ NameTablesOK out.env ∧
      ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
      out.env.names = out4.env.names ∧ out.env.name_keys = out4.env.name_keys ∧ out.checks = out4.checks ∧
      (∀ W', NativeOK W' ⟨out.checks, out.env⟩ → StoreInv W' Ghost.init out.checks out.env) ∧
      EnvOK out.t out.env synthetic.Context.LIVE
        (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (fun n => if n ∈ omittedNames decls.val recs.val then none else
            dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                    Function.update r c.d.name (some (ctorRow i0.params c)))
                  (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                    rows))) n)) ∧
      (∀ actual ∈ recs.val, SuppliedRecCert (arenaCell out4.t.scope.nodes) out.t decls.val actual) ∧
      (∀ actual ∈ recs.val, ∀ np ni nm nmin rules k ind, actual.d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ r ∈ rules.val, ∀ raw, RawTermDenotes (arenaCell out4.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
          c ∉ omittedNames decls.val recs.val) ∧
      (∀ n, SetMem used n → ∀ d, env.Environment.get out.env n = Result.ok (.Ok d) →
        (∀ raw, RawTermDenotes (arenaCell out.t.scope.nodes) d.ty raw → ∀ c, ConstIn c raw →
          c ∉ omittedNames decls.val recs.val) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
          RawTermDenotes (arenaCell out.t.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw →
            c ∉ omittedNames decls.val recs.val) ∧
      DepClosed out ∧ (MarksBelow input (arenaLen input.t.scope.nodes) → MarksBelow out (arenaLen input.t.scope.nodes)) ∧
      (∀ n d, env.Environment.get out.env n = Result.ok (.Ok d) →
        TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          TermClosed input.t r.rhs) ∧
      ∀ n, SetMem used n → ∃ d,
        (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (fun n => if n ∈ omittedNames decls.val recs.val then none else
            dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                    Function.update r c.d.name (some (ctorRow i0.params c)))
                  (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                    rows))) n)) n = some d ∧
          (∀ text, arenaCell out.env.names n.val = some text → text ∈ reservedTexts →
            d.unsafe_ = false ∧ d.«partial» = false) ∧
          ∃ (t t' : term.Terms) (ctx : synthetic.Context), builtins.validate t out.env ctx d = Result.ok (.Ok (), t') := by
  have hgen : GeneratedReads (arenaCell out4.t.scope.nodes) (alloc.vec.Vec.deref decls).val := by
    rw [vec_deref_val]
    intro d hd
    obtain ⟨⟨raw, hr, -⟩, -, hrhs, -⟩ := hRow4 d hd
    exact ⟨⟨raw, hr⟩, fun np ni nm nmin rules k ind hk r hr' =>
      let ⟨raw', h', _⟩ := hrhs np ni nm nmin rules k ind r hk hr'
      ⟨raw', h'⟩⟩
  obtain ⟨dsSup, hdsSup, htab5, hinp5, hn5, hm5, hk5, hi5, hxN5, hxL5, hok5, hlw5, hinst5, hcert, havoid⟩ :=
    verify_recs_ok hok4 hlw4 hinst4 hgen hE4.table hvr
  rw [vec_deref_val, vec_deref_val] at hdsSup hcert havoid
  simp only [vec_deref_val] at htab5
  have ht5 : ∀ {x : env.Decl}, x ∈ dsSup → ∃ a ∈ recs.val, SuppliedRow decls.val a x := fun hx =>
    forall₂_left_exists hdsSup.flip _ hx
  have hck5 : input5.checks = out4.checks := by rw [hinp5]
  have hdf5 : ∀ a ∈ recs.val, DeclFacts input5.t out4.env a.d := fun a ha =>
    (hrfs a ha).grow (hxN4.trans hxN5) hntI.1 hE4.namesWF hxNm4
  have hrow5 : ∀ x ∈ dsSup, RowOK input5.t out4.env x := by
    intro x hx
    obtain ⟨a, ha, g, hg, hgn, rfl⟩ := ht5 hx
    obtain ⟨-, -, -, -, -, ap, ai, am, an, rules, ak, i3, er, i4, hka, -⟩ := hcert a ha
    obtain ⟨gp, gi, gm, gn, grules, gk, gind, hkg⟩ := hDeclRec g hg
    have hkd : withInduct a.d.kind g.kind = .Recursor ap ai am an rules ak gind := by rw [hka, hkg]; rfl
    obtain ⟨hty, hsafe, hlt⟩ := hdf5 a ha
    refine ⟨hty, fun val hints hk => ?_, fun np ni nm nmin rules' k ind r hk hr => ?_,
      fun np ni ctors' rec refl nst all res' idx hk => ?_, fun parent cparams fields hk => ?_, hsafe, hlt,
      fun q hk => ?_⟩
    all_goals simp only [hkd] at hk
    · cases hk
    · obtain ⟨-, -, -, -, rfl, -, -⟩ := hk
      exact termClosed_mono ((hcl a ha).2 ap ai am an rules ak i3 hka r hr) (hxN4.trans hxN5)
    · cases hk
    · cases hk
    · cases hk
  have hE5 := (hE4.grow hxN5 hlw4.mem hlw5.mem hxL5).of_rows htab5 hn5 hm5 (fun n d hd => by
    split at hd
    · cases hd
    · rcases foldl_update_mem_or (·.name) (fun x => x) dsSup _ n d hd with ⟨x, hx, -, hdx⟩ | ⟨hb, -⟩
      · rw [hdx]
        exact .inr (hrow5 x hx)
      · exact .inl hb)
  have hres5 := Nat.lt_of_lt_of_le hresLt (arenaLen_le_of_extends hlw4.mem hlw5.mem hxL5)
  have hfs5 : ∀ i ∈ inds.val, DeclFacts input5.t input5.env i.d := fun i hi =>
    (hindF4 i hi).grow hxN5 hE4.namesWF hE5.namesWF (by rw [hn5]; exact ArenaExtends.refl _)
  obtain ⟨dsMeta, hdsMeta, hckOut, hnmOut, -, hkOut, -, hntOut, hokOut, hlwOut, hinstOut, hxNOut, hxLOut, hEOut, -, hvalF⟩ :=
    block_tail_ok hbv hmeta hval _ hok5 hlw5 hinst5 hE5 hres5 hfs5
  have hav := export_validate_avoid (omitted := omittedNames decls.val recs.val) hbv hdcI hokI hrowsI
    (by rw [hinp5]; exact hd4) (hxN4.trans hxN5) hok5 hlw5 hinst5 hE5 hres5 hfs5
    (fun n d hd => by
      have hnom : n ∉ omittedNames decls.val recs.val := fun hm => by
        obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
        rw [← hxn, hfresh x hx] at hd
        cases hd
      simp only [omittedNames] at hnom
      simp only [hnom, ↓reduceIte]
      exact foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _
        (foldl_update_isSome _ _ _ ⟨d, hd⟩))))
    (fun n hn => by simp only [omittedNames] at hn ⊢; simp [hn])
    (fun i hi hm => by
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
      exact hdi x hx i hi hxn) hmeta hval
  have hstOut := storeInv_of_opaque_rows hst4 hE4 hEOut (fun n d hR4 hop => by
    rcases foldl_update_mem_or (·.name) (fun x => x) decls.val _ n d hR4 with ⟨x, hx, -, hdx⟩ | ⟨h2, hneD⟩
    · obtain ⟨_, _, _, _, _, _, _, hk⟩ := hDeclRec x hx
      rw [hdx] at hop
      simp [classOf, declInfo, hk] at hop
    rcases foldl_update_mem_or (·.d.name) (ctorRow i0.params) ctors.val _ n d h2 with ⟨c, -, -, hdc⟩ | ⟨h1, -⟩
    · rw [hdc] at hop
      simp [classOf, declInfo, ctorRow] at hop
    rcases foldl_update_mem_or (·.name) (fun x => x) ds rows n d h1 with ⟨x, hx, -, hdx⟩ | ⟨-, hneS⟩
    · obtain ⟨ik, -, nv, ident, -, hxe⟩ := forall₂_left_exists hds.flip _ hx
      rw [hdx, hxe] at hop
      simp [classOf, declInfo] at hop
    have hnom : ¬ n ∈ omittedNames decls.val recs.val := fun hm => by
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
      exact hneD x hx hxn
    have hnsup : ∀ x ∈ dsSup, x.name ≠ n := fun x hx => by
      obtain ⟨a, -, g, hg, hgn, hxe⟩ := ht5 hx
      rw [hxe]
      exact hgn ▸ hneD g hg
    have hnmeta : ∀ dm ∈ dsMeta, dm.name ≠ n := fun dm hdm => by
      obtain ⟨ik, hik, ident, hdme⟩ := forall₂_left_exists hdsMeta.flip _ hdm
      obtain ⟨x, hx, nv, ident', -, hxe⟩ := forall₂_left_exists hds _ hik
      have := hneS x hx
      rw [hxe] at this
      rw [hdme]
      exact this
    unfold omittedNames at hnom
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta _ n hnmeta]
    simp only [hnom, ↓reduceIte]
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsSup _ n hnsup]
    exact hR4)
  rw [hck5] at hckOut
  obtain ⟨hinp6, -, -, -, -, dsm, hdsm, hE6⟩ := install_inductive_metadata_ok hmeta hE5 hres5
    (fun i hi => hfs5 i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hdsm
  have ht6 : input6.t = input5.t := by rw [hinp6]
  have hd6 : DepFields input6 input := by rw [hinp6, hinp5]; exact hd4
  have hxN6 : ArenaExtends input.t.scope.nodes input6.t.scope.nodes := by rw [ht6]; exact hxN4.trans hxN5
  have hdc6 : DepClosed input6 :=
    DepClosed.grow hdcI hokI hxN6
      (fun n hn => declared_of_rows hE6.table hd6.1 hn (foldl_update_isSome (·.name) (fun x => x) dsm (by
        obtain ⟨d, hd⟩ := declared_rows hrowsI hn
        have hnom : n ∉ omittedNames decls.val recs.val := fun hm => by
          obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          rw [← hxn, hfresh x hx] at hd
          cases hd
        simp only [omittedNames] at hnom
        simp only [hnom, ↓reduceIte]
        exact foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _ (foldl_update_isSome _ _ _
          (foldl_update_isSome _ _ _ ⟨d, hd⟩))))))
      hd6.2.1 hd6.2.2.2 hd6.2.2.1
  obtain ⟨hdcOut, hmkOut⟩ := validate_all_dep_marks hbv hval hE6.table (by rw [ht6]; exact hok5)
    (by rw [ht6]; exact hlw5) (by rw [ht6]; exact hinst5) hdc6
  have hclAll : ∀ n d, env.Environment.get input6.env n = Result.ok (.Ok d) →
      TermClosed input.t d.ty ∧ (∀ val hints, d.kind = .Definition val hints → TermClosed input.t val) ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
        TermClosed input.t r.rhs := by
    intro n d hget
    have hd := (env_get_rows hE6.table n d).mp hget
    rcases foldl_update_mem_or (·.name) (fun x => x) dsm _ n d hd with ⟨x, hx, -, hdx⟩ | ⟨hb, -⟩
    · obtain ⟨ik, hik, ident, hxe⟩ := forall₂_left_exists hdsm.flip _ hx
      subst hdx
      rw [hxe]
      exact ⟨hcI ik.1 (List.of_mem_zip hik).1, fun _ _ hk => (by cases hk), fun _ _ _ _ _ _ _ hk => (by cases hk)⟩
    split at hb
    · cases hb
    rename_i hnom
    rcases foldl_update_mem_or (·.name) (fun x => x) dsSup _ n d hb with ⟨x, hx, -, hdx⟩ | ⟨hb, hneSup⟩
    · obtain ⟨a, ha, g, -, -, hxe⟩ := ht5 hx
      subst hdx
      rw [hxe]
      obtain ⟨-, -, -, -, -, ap, ai, am, an, rules0, ak, i3, er, i4, hak, -⟩ := hcert a ha
      refine ⟨(hcl a ha).1, fun val hints hk => ?_, fun np ni nm nmin rules k ind hk r hr => ?_⟩
      · simp only [hak] at hk
        unfold withInduct at hk
        split at hk <;> cases hk
      · obtain ⟨ind', hka⟩ := withInduct_eq_recursor hk
        exact (hcl a ha).2 np ni nm nmin rules k ind' hka r hr
    rcases foldl_update_mem_or (·.name) (fun x => x) decls.val _ n d hb with ⟨x, hx, hxn, -⟩ | ⟨hb, -⟩
    · exfalso
      have hrec : ∃ a ∈ recs.val, a.d.name = n := by
        by_contra hno
        apply hnom
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, hxn⟩, ?_⟩
        rw [List.all_eq_true]
        intro a ha
        exact bne_iff_ne.mpr fun he => hno ⟨a, ha, he⟩
      obtain ⟨a, ha, han⟩ := hrec
      obtain ⟨y, hy, g, -, -, hye⟩ := forall₂_left_exists hdsSup _ ha
      exact hneSup y hy (by rw [hye]; exact han)
    rcases foldl_update_mem_or (·.d.name) (ctorRow i0.params) ctors.val _ n d hb with ⟨c, hc, -, hdc⟩ | ⟨hb, -⟩
    · subst hdc
      exact ⟨hcC c hc, fun _ _ hk => (by simp [ctorRow] at hk), fun _ _ _ _ _ _ _ hk => (by simp [ctorRow] at hk)⟩
    rcases foldl_update_mem_or (·.name) (fun x => x) ds rows n d hb with ⟨x, hx, -, hdx⟩ | ⟨hb, -⟩
    · obtain ⟨ik, hik, nv, ident, -, hxe⟩ := forall₂_left_exists hds.flip _ hx
      subst hdx
      rw [hxe]
      exact ⟨hcI ik.1 (List.of_mem_zip hik).1, fun _ _ hk => (by cases hk), fun _ _ _ _ _ _ _ hk => (by cases hk)⟩
    exact ⟨hEI.tyClosed n d hb, fun val hints hk => hEI.valueClosed n d val hints hb hk,
      fun np ni nm nmin rules k ind hk r hr => hEI.rhsClosed n d np ni nm nmin rules k ind r hb hk hr⟩
  obtain ⟨hevOut, -⟩ := validate_all_safe hval hE6.table hE6.namesWF
  refine ⟨dsSup, dsMeta, hdsSup, hdsMeta, hokOut, hlwOut, hinstOut, hntOut (hnt4.congr hn5 hm5 hk5 hi5),
    hxN5.trans hxNOut, hxL5.trans hxLOut, hnmOut.trans hn5, hkOut.trans hk5, hckOut, by rw [hckOut]; exact hstOut, hEOut,
    fun a ha => (hcert a ha).mono hxNOut hxLOut, havoid, hav, hdcOut,
    fun hm => hmkOut input.t.scope.nodes hokI.terms.nodesWF hxN6 (fun n _ d hd => ?_) (hd6.marksBelow hm),
    fun n d hget => hclAll n d (by rw [← hevOut]; exact hget), hvalF⟩
  obtain ⟨⟨raw, hraw, -⟩, -, hrules⟩ := hclAll n d ((env_get_rows hE6.table n d).mpr hd)
  exact ⟨⟨raw, hraw⟩, fun np ni nm nmin rules k ind hk r hr =>
    let ⟨raw', h', _⟩ := hrules np ni nm nmin rules k ind hk r hr
    ⟨raw', h'⟩⟩

#print axioms export_tail_ok

/-- `inductive::reserved_recursor_names`' loop (`inductive.rs:796-802`) gives each name the structural
name `X.rec` keyed by it. -/
theorem reserved_recursor_names_loop_keys :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env →
      ∃ new : List U32, out.1.val = recnames.val ++ new ∧
        List.Forall₂ (fun n rn => arenaCell out.2.env.name_keys rn.val = some (.Str n (toStr "rec")))
          (sliceRest iter) new ∧ ArenaExtends inp.env.name_keys out.2.env.name_keys := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho1.symm
    rw [hnil]
    exact ⟨[], by simp, .nil, ArenaExtends.refl _⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho1.symm).symm
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', -, hcell, hxk⟩ := str_name_tables hnt hsn
    obtain ⟨new, heq, hf, hx⟩ := ih iter1 { inp with env := e } recnames1 out h3 hnt'
    refine ⟨i :: new, by rw [heq, Layered.Nbe.vec_push hpush]; simp, ?_, hxk.trans hx⟩
    rw [hcons]
    exact .cons (hx _ _ hcell) hf

theorem forall₂_key_nodup {α β γ : Type} {f : β → Option γ} {g : α → γ} (hg : ∀ a a', g a = g a' → a = a') :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun a b => f b = some (g a)) xs ys → xs.Nodup → ys.Nodup
  | _, _, .nil, _ => .nil
  | _, _, @List.Forall₂.cons _ _ _ a b as' bs' hab hrest, hnd => by
    refine .cons (fun hb' => ?_) (forall₂_key_nodup hg hrest (List.nodup_cons.mp hnd).2)
    obtain ⟨a', ha', hab'⟩ := forall₂_left_exists hrest.flip _ hb'
    rw [hab] at hab'
    exact (List.nodup_cons.mp hnd).1 (hg _ _ (Option.some.inj hab') ▸ ha')

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`) gives distinct names distinct recursor
names. -/
theorem reserved_recursor_names_nodup {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (hnd : names.val.Nodup)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) : recnames.val.Nodup := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, heq, hf, -⟩ := reserved_recursor_names_loop_keys _ inp _ (recnames, inp') h1 hnt
  have hnew : recnames.val = new := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using heq
  rw [hnew]
  have hsr : sliceRest ({ slice := names, i := 0 } : core.slice.iter.Iter U32) = names.val := by simp [sliceRest]
  rw [hsr] at hf
  exact forall₂_key_nodup (fun a a' h => by cases h; rfl) hf hnd

/-- **Outer-Refinement Composition for supplied recursors (`inductive.add` → `check_block` → `generate_inner`):**
the records of a supplied-recursor block, its header, the front of `check_block` and, on the non-nested branch,
`generate_inner`'s run on the nested pass's input with the invariants `generate_inner_ok` reads, and the verification
tail's run. -/
theorem inductive_add_export_generate_inner
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame)
    {rows : U32 → Option env.Decl} {input out : parse.Input} {v : json.Value}
    {kn : nbe.Known}
    (vf : VerifierFrame)
    (hokI : StoreOK input.t.u.levels input.t.scope) (hlwI : LevelArenaWF input.t.u.levels) (hinstI : InstOK input.t)
    (hEI : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (hKI : nbe.Known.new input.env synthetic.Context.LIVE = Result.ok kn)
    (cached : CachedContextOK input) (hclosed : DeclsClosed input.t input.env)
    (unpacked : input.env.name_map.flat = none) (idle : input.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash input.views.local = Result.ok 0#usize)
    (checks : HolderOK input.t input.env input.checks.verdict_known input.checks.native)
    (base : HolderOK input.t input.env input.base_verdicts.1 input.base_verdicts.2)
    (guard : ∀ W' ev', NativeOK W' ⟨input.checks, ev'⟩ → StoreInv W' Ghost.init input.checks ev')
    (hntI : NameTablesOK input.env) (hT : IngestTablesOK input) (hV : VisibleOK input)
    (h : inductive.add input v = Result.ok (.Ok (), out)) :
    ∃ (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (recs : alloc.vec.Vec inductive.Rec) (input1 recorded input3 : parse.Input)
      (recnames : alloc.vec.Vec U32) (nst1 : inductive.Nested) (inp2 out4 : parse.Input)
      (decls : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (res : U32)
      (ils : alloc.vec.Vec U32) (i0 : inductive.Ind),
      inductive.check_block input1 inds ctors header (.Export recs) = Result.ok (.Ok (), out) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = false → DeclFacts input1.t input1.env i.d) ∧
      (∀ c ∈ ctors.val, (c.d.unsafe_ = false → DeclFacts input1.t input1.env c.d) ∧ c.fields.val ≤ 2 ^ 32) ∧
      (∀ r ∈ recs.val, r.d.unsafe_ = false → DeclFacts input1.t input1.env r.d) ∧
      (∀ r ∈ recs.val, r.d.«partial» = false ∧ r.d.params.val.Nodup) ∧
      header.names.val = inds.val.map (·.d.name) ∧
      header.np.val < 2 ^ 32 ∧
      input1 = { input with t := input1.t } ∧ input1.t.scope = input.t.scope ∧
      ArenaExtends input.t.scope.nodes input1.t.scope.nodes ∧
      ArenaExtends input.t.u.levels input1.t.u.levels ∧
      parse.Input.record_package_verdicts input1 = Result.ok recorded ∧ recorded.env = input1.env ∧
      arenaCell recorded.t.scope.nodes = arenaCell input1.t.scope.nodes ∧
      arenaCell recorded.t.u.levels = arenaCell input1.t.u.levels ∧
      inds.val[0]? = some i0 ∧
      (∀ i ∈ inds.val, TermClosed input1.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed input1.t c.d.ty) ∧
      (∀ rc ∈ recs.val, TermClosed input1.t rc.d.ty ∧
        ∀ np ni nm nmin rules k ind, rc.d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, TermClosed input1.t rule.rhs) ∧
      (blockNames inds.val ctors.val recs.val).Nodup ∧
      (∀ n ∈ blockNames inds.val ctors.val recs.val, env.Environment.taken input1.env n = Result.ok false) ∧
      (∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = header.np ∧ i.d.params.val = header.ps.val ∧
        i.all.val = header.names.val) ∧
      (∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = header.ps.val ∧ c.params = header.np ∧
        ∀ raw, RawTermDenotes (arenaCell input1.t.scope.nodes) c.d.ty raw →
          Uniform header.names.val header.levels.val header.np.val
            (inductive.literal_has_occ input1.env (Array.to_slice term.NAT_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false)
            (inductive.literal_has_occ input1.env (Array.to_slice term.STRING_LITERAL_NAMES)
              (alloc.vec.Vec.deref header.names) = Result.ok false) 0 raw) ∧
      recnames.val.length = header.names.val.length ∧
      (∀ rn ∈ recnames.val, env.Environment.taken input3.env rn = Result.ok false ∧ rn ∉ header.names.val ∧
        ∀ c ∈ ctors.val, c.d.name ≠ rn) ∧
      input3.t = recorded.t ∧ input3.checks = recorded.checks ∧ ArenaExtends input1.env.names input3.env.names ∧
      EnvOK recorded.t input3.env synthetic.Context.LIVE rows ∧
      nbe.Known.new input3.env synthetic.Context.LIVE = Result.ok kn ∧
      CachedContextOK input3 ∧ input3.context_reset = false ∧
      input3.context_source = (input3.env.synthetic_installs, input3.views.current, input3.views.generation) ∧
      input3.env.name_map.flat = none ∧ input3.views.current = none ∧
      storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash input3.views.local = Result.ok 0#usize ∧
      HolderOK input3.t input3.env input3.checks.verdict_known input3.checks.native ∧
      HolderOK input3.t input3.env input3.base_verdicts.1 input3.base_verdicts.2 ∧
      NameTablesOK input3.env ∧ (∀ rn ∈ recnames.val, RecGood input3.env rn) ∧ DepFields input3 input1 ∧
      StoreOK input3.t.u.levels input3.t.scope ∧ LevelArenaWF input3.t.u.levels ∧ InstOK input3.t ∧
      ArenaExtends input1.t.scope.nodes input3.t.scope.nodes ∧ ArenaExtends input1.t.u.levels input3.t.u.levels ∧
      (∃ input1' : parse.Input, input1'.t = recorded.t ∧ input1'.env = input1.env ∧ input1'.checks = recorded.checks ∧
        inductive.reserved_recursor_names input1' (alloc.vec.Vec.deref header.names) = Result.ok (recnames, input3)) ∧
      inductive.generate_nested input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) (.Export recs) = Result.ok (.Ok (decls, recursive, reflexive, nested, res, ils), out4) ∧
      (∃ (nst : inductive.Nested) (inp1' : parse.Input),
        inductive.Nested.new input3 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) = Result.ok (.Ok nst, inp1') ∧
        inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) ∧
      (nst1.mapping.val = [] → nested = 0#usize ∧
        inductive.generate_inner inp2 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
          (alloc.vec.Vec.deref recnames) = Result.ok (.Ok (decls, recursive, reflexive, res, ils), out4) ∧
          inp2 = { input3 with t := inp2.t, checks := inp2.checks } ∧
          ArenaExtends input3.t.scope.nodes inp2.t.scope.nodes ∧ ArenaExtends input3.t.u.levels inp2.t.u.levels ∧
          StoreOK inp2.t.u.levels inp2.t.scope ∧ LevelArenaWF inp2.t.u.levels ∧ InstOK inp2.t ∧
          HolderOK inp2.t input3.env inp2.checks.verdict_known inp2.checks.native ∧
          ∃ G', StoreInv (staticWorld inp2.t input3.env input3.context input3.context.known) G' inp2.checks
            input3.env) ∧
      (∀ i ∈ inds.val, i.recursive = recursive ∧ i.reflexive = reflexive) ∧
      ∃ (input5 input6 : parse.Input)
        (used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
        (∀ q, SetMem used q ↔ q ∈ blockNames inds.val ctors.val recs.val) ∧
        inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls)
          (alloc.vec.Vec.deref header.names) = Result.ok (.Ok (), input5) ∧
        inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
          (alloc.vec.Vec.deref ils) = Result.ok input6 ∧
        inductive.validate_all input6 used = Result.ok (.Ok (), out) := by
  obtain ⟨inds, -, ctors, header, recs, input1, hI, hC, hR, hbh, -, hcb⟩ := add_export_ok h
  obtain ⟨hnames, i0, hi0, hnp, -, hpl, hinp1⟩ := block_header_ok hbh
  obtain ⟨hsc, hok1, hlw1, hinst1, hxL⟩ := (terms_param_levels_steps hpl).ok hokI hlwI hinstI
  have hxN : ArenaExtends input.t.scope.nodes input1.t.scope.nodes := by rw [hsc]; exact ArenaExtends.refl _
  have he1 : input1.env = input.env := by rw [hinp1]
  have hck1 : input1.checks = input.checks := by rw [hinp1]
  have hT1 : IngestTablesOK input1 := by rw [hinp1]; exact hT.with_t hxN hxL
  have hV1 : VisibleOK input1 := by rw [hinp1]; exact hV.with_t
  have hnt1 : NameTablesOK input1.env := by rw [he1]; exact hntI
  have hnp' : header.np.val < 2 ^ 32 := by
    rw [hnp]
    exact (hI i0 (List.mem_of_getElem? (by simpa [vec_deref_val] using hi0))).2
  obtain ⟨recorded, hrec, hre, hrn, hrl, input3, recnames, nst1, inp2, out4, decls, recursive, reflexive,
    nested, res, ils, i0', hi0', hcI, hcC, hcR, hnd, htk, hmeta, hcp, hlenR, hcrn, ht3, hc3, hnx3, hE3, hK3, cached3,
    hrst3, hsrc3, hflat3, hcur3, hloc3, hhold3, hbase3, hnt3, hrecR, hd3, hok3, hlw3, hinst3, hxN3, hxL3,
    ⟨input1', ⟨hie, hit, hic, -⟩, hrrn⟩, hgn, hnest, hflat, hrr, htail⟩ :=
    check_block_export_ok (input := input1) hNP hRA vf hok1 hlw1 hinst1
      (by rw [he1]; exact hEI.grow hxN hlwI.mem hlw1.mem hxL) (by rw [he1]; exact hKI)
      (by rw [hinp1]; exact cached) (by rw [he1]; exact hclosed.of_cells (by rw [hsc]))
      (by rw [he1]; exact unpacked) (by rw [hinp1]; exact idle) (by rw [hinp1]; exact localLen)
      (by
        rw [he1, hck1]
        exact HolderOK.grow checks hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by
        rw [he1, show input1.base_verdicts = input.base_verdicts by rw [hinp1]]
        exact HolderOK.grow base hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _))
      (by rw [hck1]; exact guard) hnt1 hnp' hcb
  refine ⟨inds, ctors, header, recs, input1, recorded, input3, recnames, nst1, inp2, out4, decls, recursive, reflexive,
    nested, res, ils, i0', hcb, fun i hi hu => ?_,
    fun c hc => ⟨fun hu => (hC c hc).1.declFacts hT1 hV1 hnt1 hu, Nat.le_of_lt (hC c hc).2⟩,
    fun r hr hu => (hR r hr).declFacts hT1 hV1 hnt1 hu,
    fun r hr => ⟨by obtain ⟨_, _, hb⟩ := hR r hr; exact (base_decl_ok hb).2.1, (hR r hr).params_nodup⟩,
    by rw [hnames, vec_deref_val], hnp', hinp1, by rw [hsc], hxN, hxL, hrec,
    hre, hrn, hrl, hi0', hcI, hcC, hcR, hnd, htk, hmeta, hcp, hlenR, hcrn, ht3, hc3, hnx3, hE3, hK3, cached3, hrst3,
    hsrc3, hflat3, hcur3, hloc3, hhold3, hbase3, hnt3, hrecR, hd3, hok3, hlw3, hinst3, hxN3, hxL3,
    ⟨input1', hit, by rw [hie, hre], hic, hrrn⟩, hgn, hnest, hflat, hrr, htail⟩
  rw [he1]
  exact ((hI i hi).1.declFacts hT hV hntI hu).grow hxN hntI.1 hntI.1 (ArenaExtends.refl _)

#print axioms inductive_add_export_generate_inner

/-- Outer framing of an accepted `inductive.add`: the record leaves the outer fields of the input unchanged. -/
theorem inductive_add_outer_eq {input out : parse.Input} {v : json.Value}
    (h : inductive.add input v = ok (.Ok (), out)) : InputOuterEq out input := by
  obtain ⟨-, -, -, -, -, input1, -, -, -, hbh, -, hcb⟩ := add_export_ok h
  exact (check_block_outer_eq hcb).trans (block_header_outer_eq hbh)

#print axioms inductive_add_outer_eq

/-- A term decoded in a node arena whose nodes mention only levels satisfying `P` has only such levels. -/
theorem rawTermDenotes_levelsOK {nodes : Nat → Option expr_ast.Node} {P : U32 → Prop}
    (hlv : ∀ i x, nodes i = some x → NodeLevelsOK P x) {e : U32} {raw : RawTerm}
    (hr : RawTermDenotes nodes e raw) : raw.LevelsOK P := by
  induction hr with
  | sort h => exact hlv _ _ h
  | const h => exact hlv _ _ h
  | app _ _ _ ihf iha | lam _ _ _ ihf iha | pi _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | letE _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ ihs => exact ihs
  | _ => trivial

theorem substOf_paramLevels_self (ps : List U32) (φ : Assign) : substOf ps (paramLevels ps) φ = φ := by
  funext p
  unfold substOf paramLevels
  induction ps with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    cases hap : (a == p)
    · exact ih
    · have : a = p := by simpa using hap
      subst this
      rfl

/-- Substituting parameters by themselves maps a term whose levels evaluate to itself. -/
theorem rawLvlMap_params_self {levels : Nat → Option level_ast.Univ} {ps : List U32} :
    ∀ {raw : RawTerm}, raw.LevelsOK (fun l => ∃ lv, LvlEval levels l lv) →
      RawLvlMap (LevelSubst levels ps (paramLevels ps)) raw raw := by
  have hR : ∀ l, (∃ lv, LvlEval levels l lv) → LevelSubst levels ps (paramLevels ps) l l := fun l ⟨lv, h⟩ =>
    ⟨lv, h, by simp only [substOf_paramLevels_self]; exact h⟩
  intro raw
  induction raw with
  | sort l => exact fun h => .sort (hR l h)
  | const n ls => exact fun h => .const (List.forall₂_same.mpr fun l hl => hR l (h l hl))
  | app f a ihf iha => exact fun h => .app (ihf h.1) (iha h.2)
  | lam f a ihf iha => exact fun h => .lam (ihf h.1) (iha h.2)
  | pi f a ihf iha => exact fun h => .pi (ihf h.1) (iha h.2)
  | letE t v b iht ihv ihb => exact fun h => .letE (iht h.1) (ihv h.2.1) (ihb h.2.2)
  | proj n i s ihs => exact fun h => .proj (ihs h)
  | bound => exact fun _ => .bound
  | free => exact fun _ => .free
  | natLit => exact fun _ => .natLit
  | strLit => exact fun _ => .strLit
/-- Mapping levels keeps the constants a term mentions. -/
theorem rawLvlMap_constIn {R : U32 → U32 → Prop} {a b : RawTerm} (h : RawLvlMap R a b) (c : U32) :
    ConstIn c a ↔ ConstIn c b := by
  induction h with
  | bound | free | sort _ | natLit | strLit => exact Iff.rfl
  | const _ => exact Iff.rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact or_congr ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact or_congr ih1 (or_congr ih2 ih3)
  | proj _ ih => exact or_congr Iff.rfl ih

#print axioms rawLvlMap_params_self

end Layered.Check
