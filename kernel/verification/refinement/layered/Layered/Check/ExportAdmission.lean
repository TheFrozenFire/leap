import Layered.Check.InductiveEndToEnd
import Layered.Check.VerifyRecsOk
import Layered.Check.NdjsonInductive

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
    {R R' : U32 → Option env.Decl} (hst : ∀ W', StoreInv W' Ghost.init ck ev)
    (hE : EnvOK t ev synthetic.Context.LIVE R) (hE' : EnvOK t' ev' synthetic.Context.LIVE R')
    (hkeep : ∀ n d, R n = some d → classOf (some (declInfo d)) = .Opaque → R' n = some d) :
    ∀ W', StoreInv W' Ghost.init ck ev' := by
  intro W'
  have hbase := hst W'
  refine hbase.transport hbase.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h)
    hbase.cache.scopes hbase.scopesValid hbase.scopesBound hbase.lastScopeValid (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls4, hcont4⟩ := hh k v n ls hpack hhas
  have hcOp : c = .Opaque := by
    let dDef : DeclInfo := ⟨[], 0#u32, .Definition 0#u32 .Opaque, false, false⟩
    let dRec : DeclInfo :=
      ⟨[], 0#u32, .Recursor 0#usize 0#usize 0#usize 0#usize (alloc.vec.Vec.new _) false 0#u32, false, false⟩
    let Wdef : Layered.Nbe.World := { W' with decl := fun _ => some dDef }
    let Wrec : Layered.Nbe.World := { W' with decl := fun _ => some dRec }
    have h1 := (hst Wdef).valsClass v _ _ n ls c hslot rfl
    have h2 := (hst Wrec).valsClass v _ _ n ls c hslot rfl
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
        alloc.vec.Vec.deref (alloc.vec.Vec.new _), ev, synthetic.Context.LIVE,
        alloc.vec.Vec.deref (alloc.vec.Vec.new _), emptyKnown⟩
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

/-- The generated recursors no supplied recursor names (`inductive.rs:1881-1885`). -/
def omittedNames (generated : List env.Decl) (recs : List inductive.Rec) : List U32 :=
  (generated.map (·.name)).filter (fun n => recs.all (·.d.name != n))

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
    (hst4 : ∀ W', StoreInv W' Ghost.init out4.checks out4.env)
    (hds : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hDeclRec : ∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hRow4 : ∀ d ∈ decls.val, RowOK out4.t out4.env d)
    (hindF4 : ∀ i ∈ inds.val, DeclFacts out4.t out4.env i.d)
    (hE4 : EnvOK out4.t out4.env synthetic.Context.LIVE
      (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))
    (hvr : inductive.verify_recs out4 (alloc.vec.Vec.deref recs) (alloc.vec.Vec.deref decls) hnames =
      Result.ok (.Ok (), input5))
    (hmeta : inductive.install_inductive_metadata input5 (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input6)
    (hval : inductive.validate_all input6 used = Result.ok (.Ok (), out)) :
    ∃ (dsSup dsMeta : List env.Decl),
      List.Forall₂ (SuppliedRow decls.val) recs.val dsSup ∧
      List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) dsMeta ∧
      StoreOK out.t.u.levels out.t.scope ∧ LevelArenaWF out.t.u.levels ∧ InstOK out.t ∧ NameTablesOK out.env ∧
      ArenaExtends out4.t.scope.nodes out.t.scope.nodes ∧ ArenaExtends out4.t.u.levels out.t.u.levels ∧
      out.env.names = out4.env.names ∧ out.checks = out4.checks ∧
      (∀ W', StoreInv W' Ghost.init out.checks out.env) ∧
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
          c ∉ omittedNames decls.val recs.val) := by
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
  obtain ⟨dsMeta, hdsMeta, hckOut, hnmOut, -, -, -, hntOut, hokOut, hlwOut, hinstOut, hxNOut, hxLOut, hEOut, -⟩ :=
    block_tail_ok hbv hmeta hval _ hok5 hlw5 hinst5 hE5
      (Nat.lt_of_lt_of_le hresLt (arenaLen_le_of_extends hlw4.mem hlw5.mem hxL5))
      (fun i hi => (hindF4 i hi).grow hxN5 hE4.namesWF hE5.namesWF (by rw [hn5]; exact ArenaExtends.refl _))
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
  exact ⟨dsSup, dsMeta, hdsSup, hdsMeta, hokOut, hlwOut, hinstOut, hntOut (hnt4.congr hn5 hm5 hk5 hi5),
    hxN5.trans hxNOut, hxL5.trans hxLOut, hnmOut.trans hn5, hckOut, by rw [hckOut]; exact hstOut, hEOut,
    fun a ha => (hcert a ha).mono hxNOut hxLOut, havoid⟩

#print axioms export_tail_ok

end Layered.Check
