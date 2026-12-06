import Layered.Check.ValidateAllMarks
import Layered.Check.CheckBlock

/-!
# Closed Declarations across an Inductive Block

`check_block` ends with `validate_all`, which walks the type of every name of the block and the right-hand side of
every rule of its recursors. The walk leaves each root marked, and a marked root names only declared constants (the
marks are closed) and has its literals' support spelled (the marks' literal support). With the block's metadata
naming its own rows, and the earlier rows kept, the declarations stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A marked root of closed marks names only declared constants. -/
theorem RootMarked.consts {b : parse.Input} {r : U32} (hdc : DepClosed b) (h : RootMarked b r) {n : U32}
    (hn : ConstReach (arenaCell b.t.scope.nodes) r n) : Declared b n := by
  rcases h with hm | ⟨x, hx, hch, -, -, hk⟩
  · unfold DepClosed at hdc
    unfold DepMarked at hm
    cases hr : b.recording_deps
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdc hm
      exact hdc.reach hn hm
    · simp only [hr, ↓reduceIte] at hdc hm
      exact hdc.1.reach hn hm
  · exfalso
    cases hn with
    | here hx' hn' =>
      rw [hx] at hx'; cases hx'
      rw [hk] at hn'; cases hn'
    | child hx' hc _ =>
      rw [hx] at hx'; cases hx'
      rw [hch] at hc; cases hc

/-- A marked root has its literals' support spelled. -/
theorem RootMarked.literals {b : parse.Input} {r : U32} (hlit : LiteralAdmission b) (h : RootMarked b r)
    {nm : Lean.Name} (hl : LiteralAt (arenaCell b.t.scope.nodes) r nm) : Spelled b.env nm := by
  rcases h with hm | hq
  · exact hlit.memo r nm hm hl
  · exact absurd hl (hq.no_literal nm)

/-- `install_inductive_metadata` and `validate_all` (`inductive.rs:795-797`): every name of `used` with a row has
its type and its rules' right-hand sides marked or quiet leaves, and every mark stays. -/
theorem block_tail_marks (hbv : BuiltinsValidateFrame) {inX input5 out : parse.Input}
    {inds : alloc.vec.Vec inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {res : U32}
    {ils : alloc.vec.Vec U32} {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hinst : inductive.install_inductive_metadata inX (alloc.vec.Vec.deref inds) recursive reflexive nested res
      (alloc.vec.Vec.deref ils) = Result.ok input5)
    (hval : inductive.validate_all input5 used = Result.ok (.Ok (), out)) {R : U32 → Option env.Decl}
    (hokR : StoreOK inX.t.u.levels inX.t.scope) (hlwR : LevelArenaWF inX.t.u.levels) (hinstR : InstOK inX.t)
    (hER : EnvOK inX.t inX.env synthetic.Context.LIVE R) (hres' : res.val < arenaLen inX.t.u.levels)
    (hfsR : ∀ i ∈ inds.val, DeclFacts inX.t inX.env i.d) (hdc4 : DepClosed inX) :
    ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested res) (inds.val.zip ils.val) ds ∧
      ∀ n, SetMem used n → ∀ d,
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R) n = some d →
        RootMarked out d.ty ∧ ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ r ∈ rules.val, RootMarked out r.rhs := by
  obtain ⟨hinp5, -, -, -, -, ds, hds, hE5⟩ := install_inductive_metadata_ok hinst hER hres'
    (fun i hi => hfsR i (by rw [vec_deref_val] at hi; exact hi))
  rw [vec_deref_val, vec_deref_val] at hds
  have ht5 : input5.t = inX.t := by rw [hinp5]
  have hdc5 : DepClosed input5 :=
    DepClosed.grow hdc4 hokR (by rw [ht5]; exact ArenaExtends.refl _)
      (fun n hn => declared_of_rows hE5.table (by rw [hinp5]) hn (foldl_update_isSome _ _ _ (declared_rows hER.table hn)))
      (by rw [hinp5]) (by rw [hinp5]) (by rw [hinp5])
  obtain ⟨-, -, hall⟩ := validate_all_marks hbv hval hE5.table (by rw [ht5]; exact hokR) (by rw [ht5]; exact hlwR)
    (by rw [ht5]; exact hinstR) hdc5
  exact ⟨ds, hds, hall⟩

/-- Rows that keep the earlier rows, whose new rows are closed in the final store and environment, over spellings that
stay, keep the declarations closed: the earlier rows through the store's growth (their roots are closed terms of the
earlier store), the new rows by their own closure. -/
theorem DeclsClosed.of_rows {t0 t : term.Terms} {ev0 ev : env.Environment} {ctx : synthetic.Context}
    {rows R : U32 → Option env.Decl} (hdc : DeclsClosed t0 ev0) (henv0 : EnvOK t0 ev0 ctx rows)
    (hx : ArenaExtends t0.scope.nodes t.scope.nodes) (hrows : EnvRows ev R)
    (hkeep : ∀ n d, rows n = some d → R n = some d)
    (hspell : ∀ nm ∈ strLitNames, Spelled ev0 nm → Spelled ev nm)
    (hnew : ∀ n d, R n = some d → rows n = none →
      (d.«partial» = true → plainKind d.kind) ∧ (∀ m ∈ declMeta d, ∃ x, R m = some x) ∧
      ∀ root ∈ declRoots d, (∀ c, ConstReach (arenaCell t.scope.nodes) root c → ∃ x, R c = some x) ∧
        ∀ nm, LiteralAt (arenaCell t.scope.nodes) root nm → Spelled ev nm) :
    DeclsClosed t ev := by
  have hg := hdc.grow henv0 hx
  have src {m d} (hit : lookupDeclInMap ev.decls m = Result.ok (some d)) :
      R m = some d ∧ (rows m = some d ∨ rows m = none) := by
    have hR := Result.ok_injective ((hrows.map m).symm.trans hit)
    refine ⟨hR, ?_⟩
    cases hr : rows m with
    | none => exact .inr rfl
    | some d' => exact .inl (by rw [← Option.some.inj ((hkeep m d' hr).symm.trans hR)])
  have old {m d} (hr : rows m = some d) : lookupDeclInMap ev0.decls m = Result.ok (some d) := by
    rw [henv0.table.map]; exact congrArg _ hr
  have lift {n} : (∃ d', lookupDeclInMap ev0.decls n = Result.ok (some d')) →
      ∃ d', lookupDeclInMap ev.decls n = Result.ok (some d') := by
    rintro ⟨d', hd'⟩
    have hr := Result.ok_injective ((henv0.table.map n).symm.trans hd')
    exact ⟨d', by rw [hrows.map]; exact congrArg _ (hkeep n d' hr)⟩
  have liftR {n} : (∃ x, R n = some x) → ∃ d', lookupDeclInMap ev.decls n = Result.ok (some d') := by
    rintro ⟨x, hx'⟩
    exact ⟨x, by rw [hrows.map]; exact congrArg _ hx'⟩
  have spellN {nm} (hnm : nm ∈ natLitNames) : Spelled ev0 nm → Spelled ev nm :=
    hspell nm (natLit_strLit _ hnm)
  constructor
  · intro n d hit hp
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact hg.partialShape n d (old hr) hp
    · exact (hnew n d hR hr).1 hp
  · intro m d hit root mem c reach
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact lift (hg.consts m d (old hr) root mem c reach)
    · exact liftR (((hnew m d hR hr).2.2 root mem).1 c reach)
  · intro m d hit c mem
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact lift (hg.blockMeta m d (old hr) c mem)
    · exact liftR ((hnew m d hR hr).2.1 c mem)
  · intro m d hit root mem e k below cell nm hm
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact spellN hm (hg.nat m d (old hr) root mem e k below cell nm hm)
    · exact ((hnew m d hR hr).2.2 root mem).2 nm ⟨e, below, .inl ⟨⟨k, cell⟩, hm⟩⟩
  · intro m d hit root mem e s below cell nm hm
    obtain ⟨hR, hr | hr⟩ := src hit
    · exact hspell nm hm (hg.str m d (old hr) root mem e s below cell nm hm)
    · exact ((hnew m d hR hr).2.2 root mem).2 nm ⟨e, below, .inr ⟨⟨s, cell⟩, hm⟩⟩

end Layered.Check
