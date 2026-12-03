import Layered.Check.ExportWorld
import Layered.Check.InductiveEndToEnd

/-!
# Logical Soundness of a Block with Supplied Recursors

A block with supplied recursors is admitted logically as the block with generated recursors: the declaration
step of the generated block carries over to the world the block leaves, read with the omitted recursors
dropped from the binding table (`ExportWorld.lean`). The rows the block keeps avoid the omitted names: a kind
names only inductive types and constructors, which the binding table never resolves to an omitted recursor;
an old row reads over the binding table before the block, which resolves no fresh name; and the block's own
rows are validated after the omitted recursors are removed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A name the binding table resolves to a coordinate other than a recursor's is none of the names `D` that
all have recursor rows. -/
theorem not_omitted_of_coord {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    (hL : WorldAgreesC W g K L) {D : U32 → Prop}
    (hrec : ∀ c, D c → ∃ d, W.decl c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    {m : U32} {occ : Occurrence} {rc : RoleCoord (ζ := L.ζ)} (hres : L.B.resolve m = some occ)
    (hco : L.B.coord occ = some rc) (hnr : ∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (s : ι.SortIdx), rc ≠ .recr η s) :
    ¬ D m := by
  intro hm
  obtain ⟨d, hd, np, ni, nm, nmin, rules, k, ind, hk⟩ := hrec m hm
  have hrr : RowReadsAsC L d occ := hL.declSound m d occ hd hres
  obtain ⟨rc', _, _, _, hco', _, _, _, _, _, _, _, hrecC, _⟩ := hrr
  obtain ⟨ι, η, s, -, -, -, hrc, -⟩ := hrecC np ni nm nmin rules k ind hk
  rw [hco] at hco'
  cases hco'
  exact hnr η s hrc

/-- The rows a block with supplied recursors keeps, other than supplied and omitted recursors, avoid the
omitted names `D` in their terms and kinds, given the readings of the world of the generated block and of
the world before the block. -/
theorem export_kept {W₀ W : Layered.Nbe.World} {g₀ g : GenContextC} {K₀ K : U32 → Prop} {L₀ L : LogicalWorld}
    {T₀ T : term.Terms} {ev₀ : env.Environment} {rows RG : U32 → Option env.Decl} {recs : List inductive.Rec}
    {omitted : List U32}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀) (hL : WorldAgreesC W g K L)
    (hE₀ : EnvOK T₀ ev₀ synthetic.Context.LIVE rows)
    (hW₀ : ∀ n, W₀.decl n = (rows n).map declInfo) (hW : ∀ n, W.decl n = (RG n).map declInfo)
    (hL₀n : L₀.nodes = arenaCell T₀.scope.nodes) (hLn : L.nodes = arenaCell T.scope.nodes)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes)
    (hOld : ∀ n dRaw occ, rows n = some dRaw → L.B.resolve n = some occ → L₀.B.resolve n = some occ)
    (hfresh : ∀ c ∈ omitted, rows c = none)
    (hrec : ∀ c ∈ omitted, ∃ d, RG c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hnew : ∀ n d, RG n = some d → rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omitted →
      (∃ raw, RawTermDenotes L.nodes d.ty raw) ∧
      (∀ raw, RawTermDenotes L.nodes d.ty raw → ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind)) :
    ∀ n d occ, (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omitted → RG n = some d →
      L.B.resolve n = some occ →
      (∃ raw, RawTermDenotes L.nodes d.ty raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ val hints, d.kind = .Definition val hints →
        ∃ raw, RawTermDenotes L.nodes val raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) ∧
      (∀ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx →
        ∀ c ∈ ctors.val, c ∉ omitted) ∧
      (∀ ind np nf, d.kind = .Constructor ind np nf → ind ∉ omitted) ∧
      (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omitted ∧ ∀ r ∈ rules.val, r.ctor ∉ omitted ∧
          ∃ raw, RawTermDenotes L.nodes r.rhs raw ∧ ∀ c, ConstIn c raw → c ∉ omitted) := by
  intro n d occ hnr hno hd hres
  have hrecW : ∀ c, c ∈ omitted → ∃ d, W.decl c = some d ∧
      ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind := fun c hc => by
    obtain ⟨d, hd, hk⟩ := hrec c hc
    exact ⟨declInfo d, by rw [hW, hd]; rfl, hk⟩
  have hWd : W.decl n = some (declInfo d) := by rw [hW, hd]; rfl
  obtain ⟨rc, _, _, _, _, _, _, _, _, _, hind, hctor, hrecC, _⟩ := hL.declSound n _ occ hWd hres
  -- a term of an old row avoids the omitted names: it reads over the binding table before the block
  have avoidOld : ∀ {e : U32} {ps : List U32} {hnd' : ps.Nodup} {e₀ : Expr L₀.ζ ps.length 0},
      ExprDenotes L₀.E .all L₀.B L₀.nodes L₀.srcLevels ps hnd' .nil (fun _ => none) e e₀ → TermClosed T₀ e →
      ∃ raw, RawTermDenotes L.nodes e raw ∧ ∀ c, ConstIn c raw → c ∉ omitted := by
    rintro e ps hnd' e₀ hde ⟨raw, hr, -⟩
    refine ⟨raw, by rw [hLn]; exact hr.mono hx, fun c hc hco => ?_⟩
    obtain ⟨occc, hoc⟩ := exprDenotes_constIn_resolve hde raw (by rw [hL₀n]; exact hr) c hc
    obtain ⟨dc, hdc, -⟩ := hL₀.resolveSafe c occc hoc
    rw [hW₀, hfresh c hco] at hdc
    cases hdc
  have notOm : ∀ {m : U32} {occ' : Occurrence} {rc' : RoleCoord (ζ := L.ζ)}, L.B.resolve m = some occ' →
      L.B.coord occ' = some rc' →
      (∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (s : ι.SortIdx), rc' ≠ .recr η s) → m ∉ omitted :=
    fun hr hc hn => not_omitted_of_coord hL (D := (· ∈ omitted)) hrecW hr hc hn
  by_cases hold : rows n = some d
  · -- an old row
    have hres₀ := hOld n d occ hold hres
    have hW₀d : W₀.decl n = some (declInfo d) := by rw [hW₀, hold]; rfl
    obtain ⟨d', hd', hsafe⟩ := hL₀.resolveSafe n occ hres₀
    rw [hW₀d] at hd'
    cases hd'
    obtain ⟨rc₀, hnd₀, ty₀, u₀, _, hden₀, _, _, _, hdef₀, _, _, hrec₀, _⟩ := hL₀.declSound n _ occ hW₀d hres₀
    refine ⟨avoidOld hden₀ (hE₀.tyClosed n d hold), fun val hints hk => ?_, ?_, ?_, ?_⟩
    · obtain ⟨v₀, hdv, -⟩ := hdef₀ val hints hk hsafe
      exact avoidOld hdv (hE₀.valueClosed n d val hints hold hk)
    · intro np ni ctors rec refl nst all res idx hk c hc
      obtain ⟨ι, η, s, dec, -, -, -, -, -, ⟨hct, hcs⟩, -⟩ := hind np ni ctors rec refl nst all res idx hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨occC, hrC, hcC⟩ := hcs j hj
      exact notOm hrC hcC (fun _ _ h => by cases h)
    · intro ind np nf hk
      obtain ⟨ι, η, s, c, occInd, -, hrI, hcI, -⟩ := hctor ind np nf hk
      exact notOm hrI hcI (fun _ _ h => by cases h)
    · intro np ni nm nmin rules k ind hk
      obtain ⟨ι, η, sSort, dec, occInd, hps, -, -, hrI, hcI, -, -, -, -, -, hrules⟩ :=
        hrecC np ni nm nmin rules k ind hk
      obtain ⟨ι₀, η₀, sSort₀, dec₀, occInd₀, hps₀, -, -, -, -, -, -, -, -, -, hrules₀⟩ :=
        hrec₀ np ni nm nmin rules k ind hk
      refine ⟨?_, fun r hr => ⟨?_, ?_⟩⟩
      · rcases sSort with s | a
        · exact notOm hrI hcI (fun _ _ h => by cases h)
        · exact notOm hrI hcI (fun _ _ h => by cases h)
      · obtain ⟨c, occC, -, -, hrC, hcC, -⟩ := hrules r hr
        rcases sSort with s | a
        · exact notOm hrC hcC (fun _ _ h => by cases h)
        · exact notOm hrC hcC.1 (fun _ _ h => by cases h)
      · obtain ⟨c, occC, rhs₀, -, -, -, hdr, -⟩ := hrules₀ r hr
        exact avoidOld hdr (hE₀.rhsClosed n d np ni nm nmin rules k ind r hold hk hr)
  · -- a row of the block
    obtain ⟨⟨raw, hr⟩, hav, hndef, hnrec⟩ := hnew n d hd hold hnr hno
    refine ⟨⟨raw, hr, hav raw hr⟩, fun val hints hk => absurd hk (hndef val hints), ?_, ?_,
      fun np ni nm nmin rules k ind hk => absurd hk (hnrec np ni nm nmin rules k ind)⟩
    · intro np ni ctors rec refl nst all res idx hk c hc
      obtain ⟨ι, η, s, dec, -, -, -, -, -, ⟨hct, hcs⟩, -⟩ := hind np ni ctors rec refl nst all res idx hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨occC, hrC, hcC⟩ := hcs j hj
      exact notOm hrC hcC (fun _ _ h => by cases h)
    · intro ind np nf hk
      obtain ⟨ι, η, s, c, occInd, -, hrI, hcI, -⟩ := hctor ind np nf hk
      exact notOm hrI hcI (fun _ _ h => by cases h)

#print axioms export_kept

/-- A native result names only constants the world declares safely: the reserved `Bool` constructors. -/
theorem nativeResult_name_declared {W : Layered.Nbe.World} {op : nbe.NatOp} {x y : Nat} {bname : U32}
    {cls : nbe.Class} (h : NativeResult W op x y (.neutral (.const bname List.nil cls) List.nil)) :
    ∃ d, W.decl bname = some d := by
  cases op <;> simp only [NativeResult] at h <;> try (cases h)
  all_goals
    split at h <;>
    · obtain ⟨b, ⟨-, d, hd, -⟩, c, -, hv⟩ := h
      cases hv
      exact ⟨d, hd⟩

/-- The world a block with supplied recursors leaves agrees with the logical world of the block with
generated recursors once the omitted recursors are dropped, given that the world of the generated block
agrees with it and the rows the block keeps avoid the omitted names. -/
theorem export_world_agrees_of_gen {W₀ Wo : Layered.Nbe.World} {g₀ g : GenContextC} {K₀ K : U32 → Prop}
    {L₀ L : LogicalWorld} {T₀ T4 T : term.Terms} {ev₀ : env.Environment}
    {rows R4 : U32 → Option env.Decl} {dsSup dsMeta decls : List env.Decl} {recs : List inductive.Rec}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (hL : WorldAgreesC { Wo with decl := fun n => (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) R4 n).map declInfo } g K L)
    (hE₀ : EnvOK T₀ ev₀ synthetic.Context.LIVE rows) (hW₀ : ∀ n, W₀.decl n = (rows n).map declInfo)
    (hWo : ∀ n, Wo.decl n = (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n) n).map declInfo)
    (hWn : ∀ e, Wo.node e = arenaCell T.scope.nodes e.val)
    (hL₀n : L₀.nodes = arenaCell T₀.scope.nodes) (hLn : L.nodes = arenaCell T.scope.nodes)
    (hLs : L.srcLevels = arenaCell T.u.levels)
    (hx : ArenaExtends T₀.scope.nodes T.scope.nodes) (hN4 : ArenaExtends T4.scope.nodes T.scope.nodes)
    (hOld : ∀ n dRaw occ, rows n = some dRaw → L.B.resolve n = some occ → L₀.B.resolve n = some occ)
    (hfresh : ∀ g ∈ decls, rows g.name = none)
    (hDeclRec : ∀ g ∈ decls, ∃ np ni nm nmin rules k ind, g.kind = .Recursor np ni nm nmin rules k ind)
    (hSup : List.Forall₂ (SuppliedRow decls) recs dsSup) (hsupNodup : (recs.map (·.d.name)).Nodup)
    (hmeta : ∀ dm ∈ dsMeta, dm.name ∉ omittedNames decls recs ∧ ∀ a ∈ recs, dm.name ≠ a.d.name)
    (hR4 : ∀ g ∈ decls, R4 g.name = some g)
    (hcert : ∀ a ∈ recs, SuppliedRecCert (arenaCell T4.scope.nodes) T decls a)
    (hrecs : ∀ a ∈ recs, a.d.«partial» = false ∧ a.d.params.val.Nodup)
    (hdeclF : ∀ g ∈ decls, g.«partial» = false ∧ ∀ np ni nm nmin rules k ind,
      g.kind = .Recursor np ni nm nmin rules k ind →
        ind ∉ omittedNames decls recs ∧ ∀ r ∈ rules.val, r.ctor ∉ omittedNames decls recs)
    (hsupAvoid : ∀ a ∈ recs, (∀ raw, RawTermDenotes (arenaCell T4.scope.nodes) a.d.ty raw → ∀ c, ConstIn c raw →
        c ∉ omittedNames decls recs) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∀ raw,
        RawTermDenotes (arenaCell T4.scope.nodes) r.rhs raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs)
    (hsupDec : ∀ a ∈ recs, (∃ raw, RawTermDenotes (arenaCell T4.scope.nodes) a.d.ty raw) ∧
      ∀ np ni nm nmin rules k ind, a.d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, ∃ raw,
        RawTermDenotes (arenaCell T4.scope.nodes) r.rhs raw)
    (hnew : ∀ n d, dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        R4 n = some d → rows n ≠ some d → (∀ a ∈ recs, a.d.name ≠ n) → n ∉ omittedNames decls recs →
      (∃ raw, RawTermDenotes L.nodes d.ty raw) ∧
      (∀ raw, RawTermDenotes L.nodes d.ty raw → ∀ c, ConstIn c raw → c ∉ omittedNames decls recs) ∧
      (∀ val hints, d.kind ≠ .Definition val hints) ∧
      (∀ np ni nm nmin rules k ind, d.kind ≠ .Recursor np ni nm nmin rules k ind))
    (hspell : ∀ sp ∈ builtinSpellings, ¬ DroppedSpelling g (· ∈ omittedNames decls recs) sp) :
    WorldAgreesC Wo g K (L.drop (· ∈ omittedNames decls recs) (DroppedSpelling g (· ∈ omittedNames decls recs))) := by
  have hom : ∀ c ∈ omittedNames decls recs, ∃ gd ∈ decls, gd.name = c := fun c hc => by
    obtain ⟨hc1, -⟩ := List.mem_filter.mp hc
    obtain ⟨gd, hgd, rfl⟩ := List.mem_map.mp hc1
    exact ⟨gd, hgd, rfl⟩
  have hgen : ∀ c ∈ omittedNames decls recs,
      dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 c =
        R4 c := fun c hc =>
    foldl_update_eq_of_forall_ne (·.name) id dsMeta R4 c (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hc))
  refine export_world_agrees hL rfl rfl rfl rfl rfl rfl (fun _ => rfl) hWo (fun e => by rw [← hWn]) hLn hLs hN4
    hSup hsupNodup hmeta hR4 hcert hrecs hdeclF hsupAvoid hsupDec ?_ hspell ?_
  · exact export_kept (recs := recs) hL₀ hL hE₀ hW₀ (fun _ => rfl) hL₀n hLn hx hOld
      (fun c hc => by obtain ⟨gd, hgd, rfl⟩ := hom c hc; exact hfresh gd hgd)
      (fun c hc => by
        obtain ⟨gd, hgd, rfl⟩ := hom c hc
        exact ⟨gd, by rw [hgen _ hc]; exact hR4 gd hgd, hDeclRec gd hgd⟩)
      hnew
  · intro op x y bname cls hres hbo
    obtain ⟨d, hd⟩ := nativeResult_name_declared hres
    rw [hWo] at hd
    have hfe := foldl_update_eq_of_forall_ne (fun d : env.Decl => d.name) id dsMeta
      (fun n => if n ∈ omittedNames decls recs then none else
        dsSup.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) R4 n)
      bname (fun dm hdm he => (hmeta dm hdm).1 (he ▸ hbo))
    simp only [id] at hfe
    rw [hfe] at hd
    simp [hbo] at hd

/-- The declaration step of a block with generated recursors carries over to the world the block with
supplied recursors leaves, read with the omitted recursors dropped, when the agreement of the generated
world gives that of the supplied one. -/
def exportStep {S₀ : CheckedWorld} {W Wo : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {D : U32 → Prop} {S : Lean.Name → Prop} (st : DeclStreamStep S₀ ⟨W, g, K, L⟩)
    (hwa : WorldAgreesC S₀.W S₀.g S₀.K S₀.L → WorldAgreesC W g K L → WorldAgreesC Wo g K (L.drop D S)) :
    DeclStreamStep S₀ ⟨Wo, g, K, L.drop D S⟩ :=
  ⟨st.stepPre, st.preEq, fun h => hwa h (st.preserves h)⟩

#print axioms export_world_agrees_of_gen

end Layered.Check
