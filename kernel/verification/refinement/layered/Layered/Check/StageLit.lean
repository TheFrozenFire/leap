import Layered.Check.StageGate
import Layered.Check.LitCerts
import Layered.Nbe.LitInfer

/-!
# Literal-free rows at a stage

The rows of an engine whose roots decode to terms without a gated literal give the literal-free world the
literal transport needs. An environment whose declarations are closed under their literals' support names holds
no literal of a kind whose support names are not all spelled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell lookupDeclInMap)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A node below a child of a node is below the node. -/
theorem NodeBelow.lift {nodes : Nat → Option expr_ast.Node} {root c e : U32} {x : expr_ast.Node}
    (h : NodeBelow nodes c e) (hx : nodes root.val = some x) (hc : c ∈ nodeChildren x) : NodeBelow nodes root e := by
  induction h with
  | root => exact .child .root hx hc
  | child _ hn hc' ih => exact .child ih hn hc'

/-- A gated literal of a decoded term is a literal node below its root. -/
theorem RawTermDenotes.litNode {nodes : Nat → Option expr_ast.Node} {g : LitGate} {root : U32} {raw : RawTerm}
    (h : RawTermDenotes nodes root raw) (hl : RawHasLit g raw) :
    ∃ e, NodeBelow nodes root e ∧
      ((g.nat = true ∧ ∃ k, nodes e.val = some (.Nat k)) ∨ (g.str = true ∧ ∃ s, nodes e.val = some (.Str s))) := by
  induction h with
  | bound _ | free _ | sort _ | const _ => exact hl.elim
  | natLit hn => exact ⟨_, .root, .inl ⟨hl, _, hn⟩⟩
  | strLit hn => exact ⟨_, .root, .inr ⟨hl, _, hn⟩⟩
  | app hn _ _ ih1 ih2 =>
    rcases hl with hl | hl
    · obtain ⟨e, hb, he⟩ := ih1 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih2 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
  | lam hn _ _ ih1 ih2 | pi hn _ _ ih1 ih2 =>
    rcases hl with hl | hl
    · obtain ⟨e, hb, he⟩ := ih1 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih2 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
  | letE hn _ _ _ ih1 ih2 ih3 =>
    rcases hl with hl | hl | hl
    · obtain ⟨e, hb, he⟩ := ih1 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih2 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih3 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
  | proj hn _ ih =>
    obtain ⟨e, hb, he⟩ := ih hl
    exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩

/-- An environment whose declarations are closed under their literals' support names holds no gated literal when a
support name of each gated kind is not spelled. -/
theorem rows_lit_of_declsClosed {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {g : LitGate} (hDC : DeclsClosed t ev) (hr : EnvRows ev rows)
    (hnat : g.nat = true → ∃ nm ∈ natLitNames, ¬ Spelled ev nm)
    (hstr : g.str = true → ∃ nm ∈ strLitNames, ¬ Spelled ev nm) :
    ∀ n d, rows n = some d → ∀ root ∈ declRoots d, ∀ raw,
      RawTermDenotes (arenaCell t.scope.nodes) root raw → ¬ RawHasLit g raw := by
  intro n d hd root hroot raw hraw hl
  have hlook : lookupDeclInMap ev.decls n = Result.ok (some d) := by rw [hr.map n, hd]
  obtain ⟨e, hb, hlit⟩ := RawTermDenotes.litNode hraw hl
  rcases hlit with ⟨hg, k, hk⟩ | ⟨hg, s', hs⟩
  · obtain ⟨nm, hnm, hns⟩ := hnat hg
    exact hns (hDC.nat n d hlook root hroot e k hb hk nm hnm)
  · obtain ⟨nm, hnm, hns⟩ := hstr hg
    exact hns (hDC.str n d hlook root hroot e s' hb hs nm hnm)

/-- The rows of an engine whose roots decode to terms without a gated literal give a literal-free world. -/
theorem litWorld_engine_of_rows {en : nbe.Engine} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {g : LitGate} (hE : EnvOK en.t en.env ctx rows)
    (hR : ∀ n d, rows n = some d → ∀ root ∈ declRoots d, ∀ raw,
      RawTermDenotes (arenaCell en.t.scope.nodes) root raw → ¬ RawHasLit g raw) :
    LitWorld (engineWorld en) g (fun _ => False) := by
  have hclosed : ∀ n d root, rows n = some d → root ∈ declRoots d → TermClosed en.t root →
      LitTerm (engineWorld en) g (fun _ => False) root := by
    intro n d root hd hroot hcl
    obtain ⟨raw, hraw, hfb⟩ := hcl
    refine RawTermDenotes.litTerm (fun _ => rfl) hraw (hR n d hd root hroot raw hraw) fun i hi => ?_
    obtain ⟨u, -, hu⟩ := RawFree.freeIn hi
    have := freeIn_lt hu
    omega
  intro n di hdi
  rw [engineWorld_decl_rows hE.table] at hdi
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hdi
  refine ⟨hclosed n d d.ty hd (List.mem_cons_self ..) (hE.tyClosed n d hd), fun v hints hk => ?_,
    fun np ni nm nmin rules k ind hk r hr => ?_⟩
  · change d.kind = _ at hk
    exact hclosed n d v hd (by simp [declRoots, hk]) (hE.valueClosed n d v hints hd hk)
  · change d.kind = _ at hk
    exact hclosed n d r.rhs hd (by simp [declRoots, hk]; exact .inr ⟨r, hr, rfl⟩)
      (hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr)

/-- A gated literal of a decoded term is a gated literal of the node DAG. -/
theorem RawTermDenotes.termHasLit {nodes : Nat → Option expr_ast.Node} {g : LitGate} {e : U32} {raw : RawTerm}
    (h : RawTermDenotes nodes e raw) (hl : RawHasLit g raw) : TermHasLit (fun x => nodes x.val) g e := by
  induction h with
  | bound _ | free _ | sort _ | const _ => exact hl.elim
  | natLit hn => exact .nat hl hn
  | strLit hn => exact .str hl hn
  | app hn _ _ ih1 ih2 => exact hl.elim (fun h => .appL hn (ih1 h)) (fun h => .appR hn (ih2 h))
  | lam hn _ _ ih1 ih2 => exact hl.elim (fun h => .lamDom hn (ih1 h)) (fun h => .lamBody hn (ih2 h))
  | pi hn _ _ ih1 ih2 => exact hl.elim (fun h => .piDom hn (ih1 h)) (fun h => .piBody hn (ih2 h))
  | letE hn _ _ _ ih1 ih2 ih3 =>
    exact hl.elim (fun h => .letTy hn (ih1 h)) (fun h => h.elim (fun h => .letVal hn (ih2 h)) (fun h => .letBody hn (ih3 h)))
  | proj hn _ ih => exact .projRecv hn (ih hl)

/-- The string schema needs every one of its slots. -/
theorem stringTypeSchema_slots {W : World} {e : U32} (h : W.StringTypeSchema e) :
    W.known.nat ≠ none ∧ W.known.string ≠ none ∧ W.known.string_of_list ≠ none ∧ W.known.char_ ≠ none ∧
      W.known.char_of_nat ≠ none ∧ W.known.list ≠ none ∧ W.known.list_nil ≠ none ∧ W.known.list_cons ≠ none := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, h2, _, _, h3, _, _, h4, _, _, h5, _, _, h6, _, _, h7, _, _, h8, _, _, _⟩ := h
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- A fully inferred term reaches no gated literal when its world has no `Nat` for the `Nat` gate and no string
schema for the string gate. -/
theorem Replays.inferFull_noLit {W : World} {T : LocalTable} {Δ : Ctx} {e : U32} {τ : CVal} {g : LitGate}
    (h : Replays W T Δ (.infer .full CEnv.empty e τ)) (hnat : g.nat = true → W.known.nat = none)
    (hstr : g.str = true → ∀ e', ¬ W.StringTypeSchema e') : ¬ TermHasLit W.node g e := fun ht => by
  have hd := h _ (oframe_current T Δ)
  rcases Derives.inferFullLit (g := g) hd ht with ⟨hg, n, hn⟩ | ⟨hg, e', hs⟩
  · rw [hnat hg] at hn
    cases hn.1
  · exact hstr hg e' hs

theorem slice_next_total {α : Type} (it : core.slice.iter.Iter α) :
    ∃ r, core.slice.iter.IteratorSliceIter.next it = Result.ok r := by
  unfold core.slice.iter.IteratorSliceIter.next
  split <;> exact ⟨_, rfl⟩

/-- The literal check answers over an unpacked name map. -/
theorem literal_has_occ_loop_total (names : Slice U32) {ev : env.Environment} (hun : ev.name_map.flat = none) :
    ∀ (k : Nat) (iter : core.slice.iter.Iter Str), (sliceRest iter).length = k →
      ∃ b, inductive.literal_has_occ_loop names iter ev = Result.ok b := by
  intro k
  induction k with
  | zero =>
    intro iter hk
    obtain ⟨⟨o, iter1⟩, hr⟩ := slice_next_total iter
    obtain ⟨ho, -⟩ := slice_next_rest hr
    rw [List.length_eq_zero_iff.mp hk] at ho
    subst ho
    unfold inductive.literal_has_occ_loop
    rw [hr]
    simp only [bind_ok, List.head?_nil]
    exact ⟨false, rfl⟩
  | succ k ih =>
    intro iter hk
    obtain ⟨⟨o, iter1⟩, hr⟩ := slice_next_total iter
    obtain ⟨ho, hrest⟩ := slice_next_rest hr
    unfold inductive.literal_has_occ_loop
    rw [hr]
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨false, rfl⟩
    | some t =>
      have hk1 : (sliceRest iter1).length = k := by rw [hrest, List.length_tail, hk]; rfl
      simp only [Aeneas.Std.uncurry_apply_pair, env.Environment.impl.name_map, bind_ok]
      obtain ⟨o1, ho1⟩ := nameGet_total hun t
      rw [show storage.Map.get _ _ _ _ _ _ _ _ _ = Result.ok o1 from ho1, bind_ok]
      cases o1 with
      | none => exact ih iter1 hk1
      | some n =>
        dsimp only
        rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok]
        split
        · exact ⟨true, rfl⟩
        · exact ih iter1 hk1

/-- The literal check finds a literal name that resolves to one of the names. -/
theorem literal_has_occ_true {ev : env.Environment} {lits : Slice Str} {names : Slice U32}
    (hun : ev.name_map.flat = none)
    (hmem : ∃ t ∈ lits.val, ∃ n, nameGet ev t = Result.ok (some n) ∧ n ∈ names.val) :
    inductive.literal_has_occ ev lits names = Result.ok true := by
  unfold inductive.literal_has_occ SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  obtain ⟨b, hb⟩ := literal_has_occ_loop_total names hun _ _ rfl
  rw [hb]
  have hspec := literal_has_occ_loop_spec names ev _ b hb
  simp only [sliceRest, List.drop_zero] at hspec
  rw [hspec.mpr hmem]

end Layered.Check
