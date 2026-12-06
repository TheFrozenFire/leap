import Layered.Check.StageGate
import Layered.Check.LitCerts

/-!
# Literal-free rows at a stage

The rows of an engine whose roots decode to terms without a gated literal give the literal-free world the
literal transport needs. An environment whose declarations are closed under their literals' support names holds
no literal of a kind whose support names are not all spelled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell lookupDeclInMap)
open Layered.Terms Layered.Nbe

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

end Layered.Check
