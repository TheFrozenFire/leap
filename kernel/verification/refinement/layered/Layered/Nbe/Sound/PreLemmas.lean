import Layered.Nbe.Motives
import Metalean.Typing.Substitution
import Metalean.Typing.Map

/-!
# Item 4 Part 1: Pure Pre-Lemmas on `Derives` and `RepC`

Proves the four pre-lemmas of Item 4 against the exact signed-off `Layered.Nbe.Judgments` and
`Layered.Nbe.Motives` at `db1a7b6e21` (zero edits to `Code`/`Judgments`/`Motives`, zero `sorry`,
zero new axioms):
1. `footprintClosed`: `GenKnownMatch W g → FootprintClosedProp W g` (pure induction on `Derives`).
2. `scopeIndependentInfer`: `ScopeIndependentInferProp W` (pure `ANY_SCOPE` induction on `Derives`).
3. `repC_frame`: `RepCFrameProp W` (frame invariance of `RepC` with respect to `β` below `d`).
4. `repC_wk`: `RepCWkProp W` (context weakening of `RepC` along `Γ ⟶ Γ.snoc D`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalTele denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)

namespace Layered.Nbe

/-! ### 1. Footprint Monotonicity and `FootprintClosedProp` -/

theorem CFootprint.mono {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop}
    (hsub : ∀ c, K₁ c → CFootprint W g K₂ c) {c : Std.U32}
    (h : CFootprint W g K₁ c) : CFootprint W g K₂ c := by
  induction h with
  | ofKey hk => exact hsub _ hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ hedge ih => exact .step ih hedge

theorem CFootprint.of_sub {W : World} {g : GenContextC} {K₁ K₂ : Std.U32 → Prop}
    (hsub : ∀ c, K₁ c → K₂ c) {c : Std.U32}
    (h : CFootprint W g K₁ c) : CFootprint W g K₂ c :=
  h.mono (fun _ hk => .ofKey (hsub _ hk))

theorem CEnvNames.of_cell {node : Std.U32 → Option expr_ast.Node} {σ : CEnv} {i : Nat} {v c}
    (hcell : σ.cell i = some v) (hc : CValNames node v c) : CEnvNames node σ c := by
  cases σ with
  | mk s cs =>
    simp only [CEnv.cell, CEnv.cells] at hcell
    cases hget : cs[i]? with
    | none => simp [hget] at hcell
    | some opt =>
      simp [hget] at hcell
      subst hcell
      exact .cell (List.mem_of_getElem? hget) hc

theorem CEnvNames.of_restricts {node : Std.U32 → Option expr_ast.Node} {σ' σ : CEnv}
    (hres : σ'.Restricts σ) {c} (hc : CEnvNames node σ' c) : CEnvNames node σ c := by
  cases hc with
  | @cell s cs a _ hmem hva =>
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hcell' : (CEnv.mk s cs).cell i = some a := by
      simp [CEnv.cell, CEnv.cells, List.getElem?_eq_getElem hi, hget]
    exact CEnvNames.of_cell (hres.2 i a hcell') hva

theorem CEnvNames.of_push {node : Std.U32 → Option expr_ast.Node} {σ : CEnv} {a c}
    (hc : CEnvNames node (σ.push a) c) : CValNames node a c ∨ CEnvNames node σ c := by
  cases σ with
  | mk s cs =>
    cases hc with
    | cell hmem hv =>
      rcases List.mem_cons.mp hmem with h | h
      · cases h; exact Or.inl hv
      · exact Or.inr (.cell h hv)

theorem CEnvNames.empty_cells {node : Std.U32 → Option expr_ast.Node} {s c}
    (hc : CEnvNames node (CEnv.mk s List.nil) c) : False := by
  cases hc with
  | cell hmem _ => cases hmem

theorem CEnvNames.root_empty {node : Std.U32 → Option expr_ast.Node} {ps us c}
    (hc : CEnvNames node (CEnv.root ps us) c) : False :=
  CEnvNames.empty_cells hc

theorem CEnvNames.of_isRoot {node : Std.U32 → Option expr_ast.Node} {σ ps us c}
    (hr : σ.IsRoot ps us) (hc : CEnvNames node σ c) : False := by
  cases σ with | mk s cs =>
  have hnil : cs = [] := hr.1
  subst hnil
  exact CEnvNames.empty_cells hc

theorem CValNames.of_snocApp {node : Std.U32 → Option expr_ast.Node} {v a c}
    (hc : CValNames node (v.snocApp a) c) : CValNames node v c ∨ CValNames node a c := by
  cases v with
  | neutral h args =>
    cases hc with
    | neuHead hh => exact Or.inl (.neuHead hh)
    | neuSpine hmem hv =>
      rcases List.mem_append.mp hmem with h1 | h2
      · exact Or.inl (.neuSpine h1 hv)
      · cases List.mem_singleton.mp h2; exact Or.inr hv
  | _ => exact Or.inl hc

theorem CValNames.of_named {W : World} {n us v c}
    (h : W.Named n us v) (hc : CValNames W.node v c) : c = n := by
  rcases h with ⟨cls, _, rfl⟩
  cases hc with
  | neuHead hh => cases hh; rfl
  | neuSpine hmem _ => cases hmem

def TagRelNamesProp (node : Std.U32 → Option expr_ast.Node) : (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => ∀ c, CValNames node x c → CValNames node y c
  | .head => fun (x y : CHead) => ∀ c, CHeadNames node x c → CHeadNames node y c
  | .spine => fun (x y : List CVal) => ∀ c, CValListNames node x c → CValListNames node y c
  | .env => fun (x y : CEnv) => ∀ c, CEnvNames node x c → CEnvNames node y c
  | .cells => fun (x y : List (Option CVal)) =>
      ∀ c a, some a ∈ x → CValNames node a c → ∃ b, some b ∈ y ∧ CValNames node b c

theorem CValNames.of_tagRel {node : Std.U32 → Option expr_ast.Node} {fits}
    {k : TagKind} {a b : k.Code} (h : TagRel fits k a b) : TagRelNamesProp node k a b := by
  induction h with
  | neutral _ _ ihh ihs =>
    intro c hc
    cases hc with
    | neuHead h => exact .neuHead (ihh c h)
    | neuSpine hmem hv =>
      obtain ⟨b, hb, hvb⟩ := ihs c ⟨_, hmem, hv⟩
      exact .neuSpine hb hvb
  | lam _ ihe =>
    intro c hc
    cases hc with
    | lamDom h => exact .lamDom h
    | lamBody h => exact .lamBody h
    | lamEnv h => exact .lamEnv (ihe c h)
  | pi _ ihe =>
    intro c hc
    cases hc with
    | piDom h => exact .piDom h
    | piBody h => exact .piBody h
    | piEnv h => exact .piEnv (ihe c h)
  | lamType _ _ ihd ihe =>
    intro c hc
    cases hc with
    | lamTypeDom h => exact .lamTypeDom (ihd c h)
    | lamTypeBody h => exact .lamTypeBody h
    | lamTypeEnv h => exact .lamTypeEnv (ihe c h)
  | sort | nat | str | unused => intro _ hc; cases hc
  | rigid _ iht =>
    intro c hc
    cases hc with | rigid h => exact .rigid (iht c h)
  | loc _ iht =>
    intro c hc
    cases hc with
    | locTy h => exact .locTy (iht c h)
    | locVal h => exact .locVal h
  | const _ _ => intro c hc; cases hc; exact .const
  | proj _ ihr =>
    intro c hc
    cases hc with
    | projOwner => exact .projOwner
    | projRecv h => exact .projRecv (ihr c h)
  | nil => intro _ ⟨_, hm, _⟩; cases hm
  | cons _ _ iha ihr =>
    intro c ⟨v, hmem, hv⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨_, List.mem_cons_self, iha c hv⟩
    · obtain ⟨w, hw, hvw⟩ := ihr c ⟨v, hmem, hv⟩
      exact ⟨w, List.mem_cons_of_mem _ hw, hvw⟩
  | env _ ihcs =>
    intro c hc
    cases hc with
    | cell hmem hv =>
      obtain ⟨b, hb, hvb⟩ := ihcs c _ hmem hv
      exact .cell hb hvb
  | cellsNil => intro _ _ hm _; cases hm
  | none _ ihr =>
    intro c a hmem hv
    rcases List.mem_cons.mp hmem with h | h
    · cases h
    · obtain ⟨b, hb, hvb⟩ := ihr c a h hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hvb⟩
  | some _ _ iha ihr =>
    intro c a hmem hv
    rcases List.mem_cons.mp hmem with h | h
    · cases h
      exact ⟨_, List.mem_cons_self, iha c hv⟩
    · obtain ⟨b, hb, hvb⟩ := ihr c a h hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hvb⟩

theorem TagRel.symm {fits} :
    ∀ {k : TagKind} {a b : k.Code}, TagRel fits k a b → TagRel fits k b a
  | _, _, _, .neutral hh hs => .neutral (TagRel.symm hh) (TagRel.symm hs)
  | _, _, _, .lam he => .lam (TagRel.symm he)
  | _, _, _, .pi he => .pi (TagRel.symm he)
  | _, _, _, .lamType hd he => .lamType (TagRel.symm hd) (TagRel.symm he)
  | _, _, _, .sort => .sort
  | _, _, _, .nat => .nat
  | _, _, _, .str => .str
  | _, _, _, .unused => .unused
  | _, _, _, .rigid ht => .rigid (TagRel.symm ht)
  | _, _, _, .loc ht => .loc (TagRel.symm ht)
  | _, _, _, .const h₁ h₂ => .const h₂ h₁
  | _, _, _, .proj hr => .proj (TagRel.symm hr)
  | _, _, _, .nil => .nil
  | _, _, _, .cons ha hr => .cons (TagRel.symm ha) (TagRel.symm hr)
  | _, _, _, .env hcs => .env (TagRel.symm hcs)
  | _, _, _, .cellsNil => .cellsNil
  | _, _, _, .none hr => .none (TagRel.symm hr)
  | _, _, _, .some ha hr => .some (TagRel.symm ha) (TagRel.symm hr)

end Layered.Nbe

namespace Layered.Nbe.Sound

private theorem fixed_mem_nat : `Nat ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_zero : `Nat.zero ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_succ : `Nat.succ ∈ fixedSpellings := by decide
private theorem fixed_mem_string : `String ∈ fixedSpellings := by decide
private theorem fixed_mem_string_of_list : `String.ofList ∈ fixedSpellings := by decide
private theorem fixed_mem_char : `Char ∈ fixedSpellings := by decide
private theorem fixed_mem_char_of_nat : `Char.ofNat ∈ fixedSpellings := by decide
private theorem fixed_mem_list_nil : `List.nil ∈ fixedSpellings := by decide
private theorem fixed_mem_list_cons : `List.cons ∈ fixedSpellings := by decide
private theorem fixed_mem_bool_true : `Bool.true ∈ fixedSpellings := by decide
private theorem fixed_mem_bool_false : `Bool.false ∈ fixedSpellings := by decide

private theorem CCtxNames_rescope {node Δ ps sc u pa c} :
    CCtxNames node (Δ.rescope ps sc u pa) c ↔ CCtxNames node Δ c := Iff.rfl

private theorem CValNames_of_natCtor {W : World} {g : GenContextC} (hkm : GenKnownMatch W g)
    {k : Nat} {v : CVal} (h : NatCtor W k v) {c} (hc : CValNames W.node v c) :
    g.Resolved c := by
  cases k with
  | zero =>
    rcases h with ⟨z, ⟨hz, _⟩, hnamed⟩
    cases CValNames.of_named hnamed hc
    exact ⟨`Nat.zero, fixed_mem_nat_zero, hkm.nat_zero ▸ hz⟩
  | succ k =>
    rcases h with ⟨s, ⟨hs, _⟩, cls, _, rfl⟩
    cases hc with
    | neuHead hh =>
      cases hh
      exact ⟨`Nat.succ, fixed_mem_nat_succ, hkm.nat_succ ▸ hs⟩
    | neuSpine hmem hv =>
      cases List.mem_singleton.mp hmem
      cases hv

private theorem CValNames_of_nativeResult {W : World} {g : GenContextC} (hkm : GenKnownMatch W g)
    {op x y r} (h : NativeResult W op x y r) {c} (hc : CValNames W.node r c) :
    g.Resolved c := by
  cases op <;> simp only [NativeResult] at h
  all_goals first
    | (subst h; cases hc)
    | (split at h
       · rcases h with ⟨b, ⟨hb, _⟩, hnamed⟩
         cases CValNames.of_named hnamed hc
         exact ⟨`Bool.true, fixed_mem_bool_true, hkm.bool_true ▸ hb⟩
       · rcases h with ⟨b, ⟨hb, _⟩, hnamed⟩
         cases CValNames.of_named hnamed hc
         exact ⟨`Bool.false, fixed_mem_bool_false, hkm.bool_false ▸ hb⟩)

/-- **Item 4 Pre-Lemma 1 (`FootprintClosedProp`):** pure induction on `Derives`, requiring only
`GenKnownMatch W g` so the 14 `W.known` slots match `g`'s resolved fixed spellings. -/
theorem footprintClosed {W : World} {g : GenContextC} (hkm : GenKnownMatch W g) :
    FootprintClosedProp W g := by
  intro Δ f h
  induction h with
  | bound _ hcell =>
    intro c hc
    exact .ofKey (.inr (.inl (CEnvNames.of_cell hcell hc)))
  | @free Δ σ e i l h1 hloc =>
    intro c hc
    cases l with
    | mk lid lty lval =>
      cases hc with
      | neuHead hh =>
        cases hh with
        | locTy hty => exact .ofKey (.inl ⟨_, _, hloc, .inl hty⟩)
        | locVal hv => exact .ofKey (.inl ⟨_, _, hloc, .inr ⟨_, rfl, hv⟩⟩)
      | neuSpine hmem _ => cases hmem
  | sort _ _ hv =>
    intro c hc; subst hv; cases hc
  | const hnd _ _ hv =>
    intro c hc; subst hv
    cases hc with
    | neuHead hh => cases hh; exact .ofKey (.inr (.inr (.const hnd)))
    | neuSpine hmem _ => cases hmem
  | nat _ => intro c hc; cases hc
  | str _ => intro c hc; cases hc
  | lam hnd _ hres =>
    intro c hc
    cases hc with
    | lamDom h => exact .ofKey (.inr (.inr (.lamDom hnd h)))
    | lamBody h => exact .ofKey (.inr (.inr (.lamBody hnd h)))
    | lamEnv h => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres h)))
  | pi hnd _ hres =>
    intro c hc
    cases hc with
    | piDom h => exact .ofKey (.inr (.inr (.piDom hnd h)))
    | piBody h => exact .ofKey (.inr (.inr (.piBody hnd h)))
    | piEnv h => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres h)))
  | app hnd _ _ _ ihF ihA ihR =>
    intro c hc
    refine (ihR c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact (ihF x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appL hnd hy)))
    · exact (ihA x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appR hnd hy)))
  | letE hnd _ _ ihV ihB =>
    intro c hc
    refine (ihB c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact (ihV x hx).of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.letVal hnd hy)))
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.letBody hnd hx)))
  | proj hnd _ _ ihS ihR =>
    intro c hc
    refine (ihR c hc).mono ?_
    rintro x (hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact (ihS x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    · exact .ofKey (.inr (.inr (.projOwner hnd)))
  | beta _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .ofKey (.inr (.inr hx))
      · exact .ofKey (.inr (.inl (.lamEnv hx)))
    · exact .ofKey (.inr (.inl (.lamBody hx)))
  | succLit _ => intro c hc; cases hc
  | neutralApp _ =>
    intro c hc
    cases hc with
    | neuHead hh => exact .ofKey (.inr (.inl (.neuHead hh)))
    | neuSpine hmem hv =>
      rcases List.mem_append.mp hmem with h1 | h2
      · exact .ofKey (.inr (.inl (.neuSpine h1 hv)))
      · cases List.mem_singleton.mp h2; exact .ofKey (.inr (.inr hv))
  | applySpineNil =>
    intro c hc; exact .ofKey (.inr (.inl hc))
  | applySpineCons _ _ ih1 ih2 =>
    intro c hc
    refine (ih2 c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · exact (ih1 x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr ⟨_, List.mem_cons_self, hy⟩))
    · exact .ofKey (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩))
  | ctorProjNever _ _ _ hget _ =>
    intro c hc
    exact .ofKey (.inr (.inl (.neuSpine (List.mem_of_getElem? hget) hc)))
  | ctorProjChecked _ _ _ hget _ _ _ _ =>
    intro c hc
    exact .ofKey (.inr (.inl (.neuSpine (List.mem_of_getElem? hget) hc)))
  | neutralProj _ =>
    intro c hc
    cases hc with
    | neuHead hh =>
      cases hh with
      | projOwner => exact .ofKey (.inr (.inr rfl))
      | projRecv hr => exact .ofKey (.inr (.inl hr))
    | neuSpine hmem _ => cases hmem
  | strProj _ _ _ ih1 ih2 ih3 =>
    intro c hc
    refine (ih3 c hc).mono ?_
    rintro x (hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · refine (ih2 x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ih1 y hy).of_sub (fun z hz => by
          rcases hz with hz | hz
          · exact .inl hz
          · exact .inr (.inl hz))
    · exact .ofKey (.inr (.inr rfl))
  | strNil hch hni _ _ _ hchN hniN _ _ ihA _ =>
    intro c hc
    refine (ihA c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · cases CValNames.of_named hniN hx
      exact .ofSpelling ⟨`List.nil, fixed_mem_list_nil, hkm.list_nil ▸ hni.1⟩
    · cases CValNames.of_named hchN hx
      exact .ofSpelling ⟨`Char, fixed_mem_char, hkm.char_ ▸ hch.1⟩
  | strCons _ hch hco hcn hchN hcoN hcnN _ _ _ _ _ ihL ih1 ih2 ih3 ih4 _ =>
    intro c hc
    refine (ih4 c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ih3 x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · refine (ih1 y hy).mono ?_
        rintro z (hz | hz | hz)
        · exact .ofKey (.inl hz)
        · cases CValNames.of_named hcoN hz
          exact .ofSpelling ⟨`List.cons, fixed_mem_list_cons, hkm.list_cons ▸ hco.1⟩
        · cases CValNames.of_named hchN hz
          exact .ofSpelling ⟨`Char, fixed_mem_char, hkm.char_ ▸ hch.1⟩
      · refine (ih2 y hy).mono ?_
        rintro z (hz | hz | hz)
        · exact .ofKey (.inl hz)
        · cases CValNames.of_named hcnN hz
          exact .ofSpelling ⟨`Char.ofNat, fixed_mem_char_of_nat, hkm.char_of_nat ▸ hcn.1⟩
        · cases hz
    · exact ihL x hx
  | strCtor _ _ hwrap holN _ ihL ihA =>
    intro c hc
    refine (ihA c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · cases CValNames.of_named holN hx
      exact .ofSpelling ⟨`String.ofList, fixed_mem_string_of_list, hkm.string_of_list ▸ hwrap.1⟩
    · exact (ihL x hx).of_sub (fun y hy => by rcases hy with hy | hy; exact .inl hy; cases hy)
  | stringIO hst hstN =>
    intro c hc
    cases CValNames.of_named hstN hc
    exact .ofSpelling ⟨`String, fixed_mem_string, hkm.string ▸ hst.1⟩
  | stringFullSchema hst hstN _ =>
    intro c hc
    cases CValNames.of_named hstN hc
    exact .ofSpelling ⟨`String, fixed_mem_string, hkm.string ▸ hst.1⟩
  | stringFull _ hst hstN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro c hc
    cases CValNames.of_named hstN hc
    exact .ofSpelling ⟨`String, fixed_mem_string, hkm.string ▸ hst.1⟩
  | whnfRefl => intro c hc; exact .ofKey (.inr hc)
  | whnfStep _ _ ih1 ih2 =>
    intro c hc
    refine (ih2 c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · exact ih1 x hx
  | stepLocal _ _ hloc ihE ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihE x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (CEnvNames.empty_cells hy).elim
      · exact .ofKey (.inl ⟨_, _, hloc, .inr ⟨_, rfl, hy⟩⟩)
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | stepProj _ _ _ ihW ihP ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihP x hx).mono ?_
      rintro y (hy | hy | rfl)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.neuHead (.projRecv hz)))
      · exact .ofKey (.inr (.neuHead .projOwner))
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | stepNative _ _ _ _ _ hnat _ _ =>
    intro c hc
    exact .ofSpelling (CValNames_of_nativeResult hkm hnat hc)
  | stepDelta hdecl hkind hsafe _ hroot _ _ ihE ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihE x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (CEnvNames.of_isRoot hroot hy).elim
      · exact .step (.ofKey (.inr (.neuHead .const))) (.defVal hdecl hsafe hkind hy)
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | @stepIota Δ n us args d np ni nm nmin rules k induct m0 m1 m2 m3 c0 cus cargs
      rule cd cparent cparams fields σ₀ rhs res hdecl hkind _ hm0 _ _ _ _ hrule _ _ _ _ _ hroot _ _
      ihK ihE ihW ihL _ ihRhs ihS =>
    intro c hc
    have hRec : CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) res)) n :=
      .ofKey (.inr (.neuHead .const))
    have hInd : CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) res)) induct :=
      .step hRec (.recInduct hdecl hkind)
    have hRuleMem : rule ∈ rules.val := List.mem_of_find?_eq_some hrule
    have hCargs : ∀ a ∈ cargs, ∀ y, CValNames W.node a y →
        CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us .Recursor) args) res)) y := by
      intro a ha y hy
      refine (ihL y (.neuSpine ha hy)).mono ?_
      rintro z (hz | hz)
      · exact .ofKey (.inl hz)
      · refine (ihW z hz).mono ?_
        rintro w (hw | hw)
        · exact .ofKey (.inl hw)
        · refine (ihE w hw).mono ?_
          rintro u (hu | rfl | hu)
          · exact .ofKey (.inl hu)
          · exact hInd
          · refine (ihK u hu).mono ?_
            rintro q (hq | rfl | hq)
            · exact .ofKey (.inl hq)
            · exact hInd
            · exact .ofKey (.inr (.neuSpine (List.mem_of_getElem? hm0) hq))
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihRhs x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (CEnvNames.of_isRoot hroot hy).elim
      · exact .step hRec (.recRuleRhs hdecl hkind hRuleMem hy)
    · rcases List.mem_append.mp hv with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_take hv1) hxv))
        · exact hCargs v (List.mem_of_mem_drop hv2) x hxv
      · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_drop hv3) hxv))
  | @stepQuot Δ n us cls args m0 mc mus x0 x1 rep f r1 r _ _ hm0 _ _ hf _ _ _ ihW _ ihA ihS =>
    intro c hc
    have hRep : ∀ y, CValNames W.node rep y →
        CFootprint W g (Form.inputNames W Δ (.step (.neutral (.const n us cls) args) r)) y := by
      intro y hy
      refine (ihW y (.neuSpine (by simp) hy)).mono ?_
      rintro z (hz | hz)
      · exact .ofKey (.inl hz)
      · exact .ofKey (.inr (.neuSpine (List.mem_of_getElem? hm0) hz))
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihA x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact .ofKey (.inr (.neuSpine (List.mem_of_getElem? hf) hy))
      · exact hRep y hy
    · exact .ofKey (.inr (.neuSpine (List.mem_of_mem_drop hv) hxv))
  | iotaPlain => intro c hc; exact .ofKey (.inr (.inr hc))
  | iotaKLike _ ih => exact ih
  | etaSame => intro c hc; exact .ofKey (.inr (.inr hc))
  | etaExpand _ _ ih => exact ih
  | litSame => intro c hc; exact .ofKey (.inr hc)
  | litNat hnc =>
    intro c hc; exact .ofSpelling (CValNames_of_natCtor hkm hnc hc)
  | litStr _ _ ih1 ih2 =>
    intro c hc
    refine (ih2 c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · exact ih1 x hx
  | kCtor _ _ hi _ hdecl hkind hhead hnamed _ _ _ _ ihV ihW ihS _ _ _ =>
    intro c hc
    subst hi
    have hCtorMem : _ ∈ _ := List.mem_of_head? hhead
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · cases CValNames.of_named hnamed hx
      exact .step (.ofKey (.inr (.inl rfl))) (.indCtor hdecl hkind hCtorMem)
    · refine (ihW x (.neuSpine (List.mem_of_mem_take hv) hxv)).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihV y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr hz))
  | structEta _ _ _ _ _ hdecl hkind _ hctor _ _ _ hnamed _ _ ihV ihW _ ihS ihF =>
    intro c hc
    have hCtorMem : _ ∈ _ := List.mem_of_getElem? hctor
    refine (ihF c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inr hx))
    · exact .ofKey (.inr (.inl rfl))
    · refine (ihS x hx).mono ?_
      rintro y (hy | hy | ⟨v, hv, hyv⟩)
      · exact .ofKey (.inl hy)
      · cases CValNames.of_named hnamed hy
        exact .step (.ofKey (.inr (.inl rfl))) (.indCtor hdecl hkind hCtorMem)
      · refine (ihW y (.neuSpine (List.mem_of_mem_take hv) hyv)).mono ?_
        rintro z (hz | hz)
        · exact .ofKey (.inl hz)
        · exact (ihV z hz).of_sub (fun w hw => by
            rcases hw with hw | hw
            · exact .inl (CCtxNames_rescope.mp hw)
            · exact .inr (.inr hw))
  | etaFieldsDone => intro c hc; exact .ofKey (.inr (.inr (.inr hc)))
  | etaFieldsNext _ _ _ _ ihP ihA ihN =>
    intro c hc
    refine (ihN c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · refine (ihA x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact .ofKey (.inr (.inr (.inr hy)))
      · exact (ihP y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | rfl
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.inl rfl)))
  | instManyNil => intro c hc; exact .ofKey (.inr (.inl hc))
  | instManyCons _ _ _ _ ihW ihI ihM =>
    intro c hc
    refine (ihM c hc).mono ?_
    rintro x (hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
      · exact .ofKey (.inr (.inr ⟨_, List.mem_cons_self, hy⟩))
    · exact .ofKey (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩))
  | majorPremise _ _ _ _ _ ihC ihM ihW ihD =>
    intro c hc
    refine (ihD c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · refine (ihM y hy).mono ?_
        rintro z (hz | hz | hz)
        · exact .ofKey (.inl hz)
        · exact (ihC z hz).of_sub (fun w hw => by
            rcases hw with hw | rfl; exact .inl hw; exact .inr (.inl rfl))
        · exact .ofKey (.inr (.inr hz))
  | domLam _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.lamEnv hx)
      · exact .inr (.lamDom hx))
  | domPi _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.piEnv hx)
      · exact .inr (.piDom hx))
  | domLamType => intro c hc; exact .ofKey (.inr (.lamTypeDom hc))
  | constType hdecl _ hroot _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · exact (CEnvNames.of_isRoot hroot hx).elim
    · exact .step (.ofKey (.inr rfl)) (.ty hdecl hx)
  | headRigid => intro c hc; exact .ofKey (.inr (.rigid hc))
  | headLoc => intro c hc; exact .ofKey (.inr (.locTy hc))
  | headConst _ _ _ _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by rcases hx with hx | rfl; exact .inl hx; exact .inr .const)
  | headProj _ _ ihV ihP =>
    intro c hc
    refine (ihP c hc).mono ?_
    rintro x (hx | hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.projRecv hx))
    · exact (ihV x hx).of_sub (fun y hy => by
        rcases hy with hy | hy; exact .inl hy; exact .inr (.projRecv hy))
    · exact .ofKey (.inr .projOwner)
  | inferBound _ hcell _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl hx; exact .inr (.inl (CEnvNames.of_cell hcell hx)))
  | inferFree _ hloc =>
    intro c hc; exact .ofKey (.inl ⟨_, _, hloc, .inl hc⟩)
  | inferSort _ _ _ => intro c hc; cases hc
  | inferConst hnd _ _ _ _ _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | rfl; exact .inl hx; exact .inr (.inr (.const hnd)))
  | inferNat _ hres hnamed =>
    intro c hc
    cases CValNames.of_named hnamed hc
    exact .ofSpelling ⟨`Nat, fixed_mem_nat, hkm.nat ▸ hres.1⟩
  | inferStr _ _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by rcases hx with hx | hx; exact .inl hx; cases hx)
  | appIOUses hnd _ _ _ _ _ _ ihF ihW ihA ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · exact (ihA x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appR hnd hy)))
  | appIOAvoids hnd _ _ _ _ _ ihF ihW ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · cases hx
  | appFullUses hnd _ _ _ _ _ _ _ _ _ _ ihF ihW _ _ _ _ ihA ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · exact (ihA x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.appR hnd hy)))
  | appFullAvoids hnd _ _ _ _ _ _ _ _ _ ihF ihW _ _ _ _ ihI =>
    intro c hc
    refine (ihI c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihF y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | hz
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.appL hnd hz)))
    · cases hx
  | lamIO hnd _ _ hres ihD =>
    intro c hc
    cases hc with
    | lamTypeDom hd =>
      exact (ihD c hd).of_sub (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
        · exact .inr (.inr (.lamDom hnd hx)))
    | lamTypeBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
    | lamTypeEnv he => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres he)))
  | lamFull hnd _ _ _ _ _ _ _ hres _ _ ihD _ =>
    intro c hc
    cases hc with
    | lamTypeDom hd =>
      exact (ihD c hd).of_sub (fun x hx => by
        rcases hx with hx | hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
        · exact .inr (.inr (.lamDom hnd hx)))
    | lamTypeBody hb => exact .ofKey (.inr (.inr (.lamBody hnd hb)))
    | lamTypeEnv he => exact .ofKey (.inr (.inl (CEnvNames.of_restricts hres he)))
  | inferPi _ _ _ _ _ _ _ _ _ _ _ _ _ => intro c hc; cases hc
  | letIO hnd _ _ ihV ihB =>
    intro c hc
    refine (ihB c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact (ihV x hx).of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.letVal hnd hy)))
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.letBody hnd hx)))
  | letFull hnd _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihV ihB =>
    intro c hc
    refine (ihB c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact (ihV x hx).of_sub (fun y hy => by
          rcases hy with hy | hy | hy
          · exact .inl hy
          · exact .inr (.inl hy)
          · exact .inr (.inr (.letVal hnd hy)))
      · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.letBody hnd hx)))
  | inferProj hnd _ _ _ ihS ihV ihP =>
    intro c hc
    refine (ihP c hc).mono ?_
    rintro x (hx | hx | hx | rfl)
    · exact .ofKey (.inl hx)
    · exact (ihV x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    · exact (ihS x hx).of_sub (fun y hy => by
        rcases hy with hy | hy | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.projRecv hnd hy)))
    · exact .ofKey (.inr (.inr (.projOwner hnd)))
  | ioOfFull _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl (CCtxNames_rescope.mp hx); exact .inr hx)
  | vSortIO => intro c hc; cases hc
  | vSortFull _ => intro c hc; cases hc
  | vNat hres hnamed =>
    intro c hc
    cases CValNames.of_named hnamed hc
    exact .ofSpelling ⟨`Nat, fixed_mem_nat, hkm.nat ▸ hres.1⟩
  | vStr _ ih => exact ih
  | vLamIO _ ih =>
    intro c hc
    cases hc with
    | lamTypeDom hd => exact ih c hd
    | lamTypeBody hb => exact .ofKey (.inr (.lamBody hb))
    | lamTypeEnv he => exact .ofKey (.inr (.lamEnv he))
  | vLamFull _ _ _ _ _ _ _ _ ihD _ =>
    intro c hc
    cases hc with
    | lamTypeDom hd => exact ihD c hd
    | lamTypeBody hb => exact .ofKey (.inr (.lamBody hb))
    | lamTypeEnv he => exact .ofKey (.inr (.lamEnv he))
  | vPiIO _ _ _ => intro c hc; cases hc
  | vPiFull _ _ _ _ _ _ _ _ _ _ _ _ => intro c hc; cases hc
  | vLamTypeFull _ _ _ _ _ _ _ _ _ _ _ _ => intro c hc; cases hc
  | vNeutral _ _ ihH ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · cases hx with
      | neuHead hh => exact .ofKey (.inr (.neuHead hh))
      | neuSpine hm _ => cases hm
    · exact (ihH x hx).of_sub (fun y hy => by
        rcases hy with hy | hy; exact .inl hy; exact .inr (.neuHead hy))
    · exact .ofKey (.inr (.neuSpine hv hxv))
  | vtypeVariant htv _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx
      · exact .inl hx
      · exact .inr (CValNames.of_tagRel (TagRel.symm htv) x hx))
  | vtypeIOOfFull _ ih =>
    intro c hc
    exact (ih c hc).of_sub (fun x hx => by
      rcases hx with hx | hx; exact .inl (CCtxNames_rescope.mp hx); exact .inr hx)
  | spineNil => intro c hc; exact .ofKey (.inr (.inr (.inl hc)))
  | spineAppIO _ _ _ _ ihW ihI ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · rcases CValNames.of_snocApp hx with hx | hx
      · exact .ofKey (.inr (.inl hx))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hx⟩)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inl hz)))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hy⟩)))
    · exact .ofKey (.inr (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩)))
  | spineAppFull _ _ _ _ _ _ _ _ ihW _ _ _ _ ihI ihS =>
    intro c hc
    refine (ihS c hc).mono ?_
    rintro x (hx | hx | hx | ⟨v, hv, hxv⟩)
    · exact .ofKey (.inl hx)
    · rcases CValNames.of_snocApp hx with hx | hx
      · exact .ofKey (.inr (.inl hx))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hx⟩)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inl hz)))
      · exact .ofKey (.inr (.inr (.inr ⟨_, List.mem_cons_self, hy⟩)))
    · exact .ofKey (.inr (.inr (.inr ⟨v, List.mem_cons_of_mem _ hv, hxv⟩)))
  | instPi _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .ofKey (.inr (.inr hx))
      · exact .ofKey (.inr (.inl (.piEnv hx)))
    · exact .ofKey (.inr (.inl (.piBody hx)))
  | instLamType _ ih =>
    intro c hc
    refine (ih c hc).mono ?_
    rintro x (hx | hx | hx)
    · exact .ofKey (.inl hx)
    · rcases CEnvNames.of_push hx with hx | hx
      · exact .ofKey (.inr (.inr hx))
      · exact .ofKey (.inr (.inl (.lamTypeEnv hx)))
    · exact .ofKey (.inr (.inl (.lamTypeBody hx)))
  | projType _ hdecl hkind hctors _ _ _ _ _ _ _ _ _ ihW _ ihC ihM ihF ihW2 ihD _ =>
    intro c hc
    refine (ihD c hc).mono ?_
    rintro x (hx | hx)
    · exact .ofKey (.inl hx)
    · refine (ihW2 x hx).mono ?_
      rintro y (hy | hy)
      · exact .ofKey (.inl hy)
      · refine (ihF y hy).mono ?_
        rintro z (hz | hz | rfl | hz)
        · exact .ofKey (.inl hz)
        · exact .ofKey (.inr (.inl hz))
        · exact .ofKey (.inr (.inr (.inr rfl)))
        · refine (ihM z hz).mono ?_
          rintro w (hw | hw | ⟨v, hv, hwv⟩)
          · exact .ofKey (.inl hw)
          · refine (ihC w hw).mono ?_
            rintro q (hq | rfl)
            · exact .ofKey (.inl hq)
            · exact .step (.ofKey (.inr (.inr (.inr rfl)))) (.indCtor hdecl hkind (by rw [hctors]; exact List.mem_cons_self))
          · refine (ihW w (.neuSpine (List.mem_of_mem_take hv) hwv)).mono ?_
            rintro q (hq | hq)
            · exact .ofKey (.inl hq)
            · exact .ofKey (.inr (.inr (.inl hq)))
  | projFieldsDone => intro c hc; exact .ofKey (.inr (.inr (.inr hc)))
  | projFieldsUses _ _ _ _ _ _ _ _ _ ihW _ _ ihP ihI ihN =>
    intro c hc
    refine (ihN c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inr hz)))
      · exact (ihP y hy).of_sub (fun z hz => by
          rcases hz with hz | hz | rfl
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr (.inl rfl)))
  | projFieldsAvoids _ _ _ _ _ _ ihW ihI ihN =>
    intro c hc
    refine (ihN c hc).mono ?_
    rintro x (hx | hx | rfl | hx)
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.inl hx))
    · exact .ofKey (.inr (.inr (.inl rfl)))
    · refine (ihI x hx).mono ?_
      rintro y (hy | hy | hy)
      · exact .ofKey (.inl hy)
      · exact (ihW y hy).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; exact .inr (.inr (.inr hz)))
      · cases hy
  | _ => intro _ hc; cases hc

/-! ### 2. Pure `ANY_SCOPE` Scope-Independence (`ScopeIndependentInferProp`) -/

-- Every universe level occurring in a `CHead` / `CVal` is constant (`Lvl.AllowedIn []`),
-- and no closures occur.
mutual
  inductive CHeadMono : CHead → Prop where
    | rigid {lvl ty} : CValMono ty → CHeadMono (.rigid lvl ty)
    | loc {id idx ty val} : CValMono ty → CHeadMono (.loc id idx ty val)
    | const {n us cls} : (∀ u ∈ us, Lvl.AllowedIn [] u) → CHeadMono (.const n us cls)
    | proj {owner field recv} : CValMono recv → CHeadMono (.proj owner field recv)

  inductive CValMono : CVal → Prop where
    | neutral {h args} : CHeadMono h → (∀ (i : Nat) (hi : i < args.length), CValMono (args[i]'hi)) →
        CValMono (.neutral h args)
    | sort {u} : Lvl.AllowedIn [] u → CValMono (.sort u)
    | nat {n} : CValMono (.nat n)
    | str {e} : CValMono (.str e)
    | unused : CValMono .unused
end

private theorem Lvl.allowedIn_under_of_nil {u : Lvl} {σ : CEnv} {ps : List Std.U32}
    (h : Lvl.AllowedIn [] u) : Lvl.AllowedIn ps (u.under σ) := by
  intro φ₁ φ₂ _
  exact h (σ.subst φ₁) (σ.subst φ₂) (fun _ hm => by cases hm)

private theorem Lvl.allowedIn_of_nil {u : Lvl} {ps : List Std.U32}
    (h : Lvl.AllowedIn [] u) : Lvl.AllowedIn ps u := by
  intro φ₁ φ₂ _
  exact h φ₁ φ₂ (fun _ hm => by cases hm)

private theorem Lvl.allowedIn_zero : Lvl.AllowedIn [] Lvl.zero := fun _ _ _ => rfl

private theorem CValMono_of_named {W : World} {n us v}
    (h : W.Named n us v) (hus : ∀ u ∈ us, Lvl.AllowedIn [] u) : CValMono v := by
  rcases h with ⟨c, _, rfl⟩
  exact .neutral (.const hus) (fun _ hi => by cases hi)

private theorem CValMono_of_apply_neutral {W : World} {Δ f a r}
    (hf : CValMono f) (ha : CValMono a)
    (hneu : f.IsNeutral) (hd : Derives W Δ (.apply f a r)) : CValMono r := by
  cases hd with
  | beta _ => cases hneu
  | succLit _ => exact .nat
  | @neutralApp _ h args _ _ =>
    cases hf with
    | neutral hh hargs =>
      refine .neutral hh (fun i hi => ?_)
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < args.length
      · rw [List.getElem_append_left hlt]; exact hargs i hlt
      · have heq : i = args.length := by omega
        subst heq
        simpa using ha

private theorem CValMono_of_strList {W : World} {Δ check cs r}
    (h : Derives W Δ (.strList check cs r)) : CValMono r := by
  generalize hf : Form.strList check cs r = f at h
  induction h generalizing check cs r with
  | strNil _ _ _ _ _ hchN hniN happ _ _ _ =>
    cases hf
    have hniM : CValMono _ := CValMono_of_named hniN (fun u hu => by
      cases List.mem_singleton.mp hu; exact Lvl.allowedIn_zero)
    have hchM : CValMono _ := CValMono_of_named hchN (fun _ hu => by cases hu)
    rcases hniN with ⟨_, _, rfl⟩
    exact CValMono_of_apply_neutral hniM hchM trivial happ
  | @strCons Δ check c cs ch co cn chC coC cnC L C1 Ch P r T hL h1 h2 h3 h4 h5 h6 ha1 ha2 ha3 ha4 hvt
      ihL ih1 ih2 ih3 ih4 ihV =>
    cases hf
    have hcoM : CValMono coC := CValMono_of_named h5 (fun u hu => by
      cases List.mem_singleton.mp hu; exact Lvl.allowedIn_zero)
    have hchM : CValMono chC := CValMono_of_named h4 (fun _ hu => by cases hu)
    have hcnM : CValMono cnC := CValMono_of_named h6 (fun _ hu => by cases hu)
    rcases h5 with ⟨_, _, rfl⟩
    rcases h6 with ⟨_, _, rfl⟩
    have hC1M := CValMono_of_apply_neutral hcoM hchM trivial ha1
    have hChM := CValMono_of_apply_neutral hcnM .nat trivial ha2
    have hC1Neu : C1.IsNeutral := by
      cases ha1 with
      | succLit _ => exact False.elim (by cases ha3)
      | neutralApp _ => trivial
    have hPM := CValMono_of_apply_neutral hC1M hChM hC1Neu ha3
    have hPNeu : P.IsNeutral := by
      cases ha3 with
      | beta _ => cases hC1Neu
      | succLit _ => exact False.elim (by cases ha4)
      | neutralApp _ => trivial
    exact CValMono_of_apply_neutral hPM (ihL rfl) hPNeu ha4
  | _ => cases hf

private def TagRelMonoProp : (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => CValMono x → CValMono y
  | .head => fun (x y : CHead) => CHeadMono x → CHeadMono y
  | .spine => fun (x y : List CVal) => (∀ (i : Nat) (hi : i < x.length), CValMono (x[i]'hi)) →
      (∀ (i : Nat) (hi : i < y.length), CValMono (y[i]'hi))
  | .env => fun _ _ => True
  | .cells => fun _ _ => True

private theorem CValMono_of_tagRel {fits}
    {k : TagKind} {a b : k.Code} (h : TagRel fits k a b) : TagRelMonoProp k a b := by
  induction h with
  | neutral _ _ ihh ihs =>
    intro hm; cases hm with | neutral h1 h2 => exact .neutral (ihh h1) (ihs h2)
  | lam _ _ | pi _ _ | lamType _ _ _ _ => intro hm; cases hm
  | sort => intro hm; exact hm
  | nat => intro _; exact .nat
  | str => intro _; exact .str
  | unused => intro _; exact .unused
  | rigid _ iht => intro hm; cases hm with | rigid h => exact .rigid (iht h)
  | loc _ iht => intro hm; cases hm with | loc h => exact .loc (iht h)
  | const _ _ => intro hm; cases hm with | const h => exact .const h
  | proj _ ihr => intro hm; cases hm with | proj h => exact .proj (ihr h)
  | nil => intro _ _ hi; cases hi
  | cons _ _ iha ihr =>
    intro hm i hi
    cases i with
    | zero => exact iha (hm 0 (Nat.zero_lt_succ _))
    | succ j => exact ihr (fun k hk => hm (k + 1) (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hi)
  | env _ _ | cellsNil | none _ _ | some _ _ _ _ => trivial

/-- Inductive predicate characterizing which `Form`s transport across `Δ.rescope ps sc u p`:
all non-`.full` forms transport unconditionally; `.infer .full` transports when `Δ.unsafe_ = false`
and `TermMonomorphic W e`; `.vtype .full` / `.headTy .full` / `.spine .full` / `.stringType .full`
/ `.strList true` transport when `Δ.unsafe_ = false` and their inputs are `CValMono` (closure-free
and universe-parameter-free). -/
private def RescopeOk (W : World) (Δ : Ctx) : Form → Prop
  | .infer .full _ e _ => Δ.unsafe_ = false ∧ TermMonomorphic W e
  | .vtype .full v _ => Δ.unsafe_ = false ∧ CValMono v
  | .headTy .full h _ => Δ.unsafe_ = false ∧ CHeadMono h
  | .spine .full _ _ args _ => Δ.unsafe_ = false ∧ ∀ a ∈ args, CValMono a
  | .stringType .full _ _ => Δ.unsafe_ = false
  | .strList true _ _ => Δ.unsafe_ = false
  | .checkValue _ _ v t => Δ.unsafe_ = false ∧ TermMonomorphic W v ∧ TermMonomorphic W t
  | _ => True

private theorem derives_rescope_aux {W : World} {Δ : Ctx} {f : Form}
    (h : Derives W Δ f) :
    ∀ ps sc u p, RescopeOk W Δ f → Derives W (Δ.rescope ps sc u p) f := by
  induction h with
  | bound h1 h2 => intro _ _ _ _ _; exact .bound h1 h2
  | free h1 h2 => intro _ _ _ _ _; exact .free h1 h2
  | sort h1 h2 h3 => intro _ _ _ _ _; exact .sort h1 h2 h3
  | const h1 h2 h3 h4 => intro _ _ _ _ _; exact .const h1 h2 h3 h4
  | nat h1 => intro _ _ _ _ _; exact .nat h1
  | str h1 => intro _ _ _ _ _; exact .str h1
  | lam h1 h2 h3 => intro _ _ _ _ _; exact .lam h1 h2 h3
  | pi h1 h2 h3 => intro _ _ _ _ _; exact .pi h1 h2 h3
  | app h1 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .app h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | letE h1 _ _ ih1 ih2 =>
    intro ps sc u p _; exact .letE h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | proj h1 _ _ ih1 ih2 =>
    intro ps sc u p _; exact .proj h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | beta _ ih => intro ps sc u p _; exact .beta (ih ps sc u p trivial)
  | succLit h1 => intro _ _ _ _ _; exact .succLit h1
  | neutralApp h1 => intro _ _ _ _ _; exact .neutralApp h1
  | applySpineNil => intro _ _ _ _ _; exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 =>
    intro ps sc u p _; exact .applySpineCons (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | ctorProjNever h1 h2 h3 h4 h5 => intro _ _ _ _ _; exact .ctorProjNever h1 h2 h3 h4 h5
  | ctorProjChecked h1 h2 h3 h4 hv _ _ ihP =>
    intro ps sc u p _
    exact .ctorProjChecked h1 h2 h3 h4 (by simpa [Ctx.rescope] using hv) (ihP ps sc u p trivial)
  | neutralProj h1 => intro _ _ _ _ _; exact .neutralProj h1
  | strProj _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .strProj (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | @strNil Δ check ch ni co cn ol chC niC r T h1 h2 h3 h4 h5 h6 h7 happ hvt ihA ihV =>
    intro ps sc u p hok
    refine @Derives.strNil W (Δ.rescope ps sc u p) check ch ni co cn ol chC niC r T
      h1 h2 h3 h4 h5 h6 h7 (ihA ps sc u p trivial) ?_
    intro hck; subst hck
    have hniM : CValMono niC := CValMono_of_named h7 (fun lv hlv => by
      cases List.mem_singleton.mp hlv; exact Lvl.allowedIn_zero)
    have hchM : CValMono chC := CValMono_of_named h6 (fun _ hlv => by cases hlv)
    rcases h7 with ⟨_, _, rfl⟩
    exact ihV rfl ps sc u p ⟨hok, CValMono_of_apply_neutral hniM hchM trivial happ⟩
  | @strCons Δ check c cs ch co cn chC coC cnC L C1 Ch P r T hL h1 h2 h3 h4 h5 h6 ha1 ha2 ha3 ha4 hvt
      ihL ih1 ih2 ih3 ih4 ihV =>
    intro ps sc u p hok
    have hL' : Derives W (Δ.rescope ps sc u p) (.strList check cs L) := by
      cases check
      · exact ihL ps sc u p trivial
      · exact ihL ps sc u p hok
    refine @Derives.strCons W (Δ.rescope ps sc u p) check c cs ch co cn chC coC cnC L C1 Ch P r T
      hL' h1 h2 h3 h4 h5 h6 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial) ?_
    intro hck; subst hck
    have hcoM : CValMono coC := CValMono_of_named h5 (fun lv hlv => by
      cases List.mem_singleton.mp hlv; exact Lvl.allowedIn_zero)
    have hchM : CValMono chC := CValMono_of_named h4 (fun _ hlv => by cases hlv)
    have hcnM : CValMono cnC := CValMono_of_named h6 (fun _ hlv => by cases hlv)
    rcases h5 with ⟨_, _, rfl⟩
    rcases h6 with ⟨_, _, rfl⟩
    have hC1M := CValMono_of_apply_neutral hcoM hchM trivial ha1
    have hChM := CValMono_of_apply_neutral hcnM .nat trivial ha2
    have hC1Neu : C1.IsNeutral := by cases ha1 with | succLit _ => cases ha3 | neutralApp _ => trivial
    have hPM := CValMono_of_apply_neutral hC1M hChM hC1Neu ha3
    have hPNeu : P.IsNeutral := by cases ha3 with | beta _ => cases hC1Neu | succLit _ => cases ha4 | neutralApp _ => trivial
    exact ihV rfl ps sc u p ⟨hok, CValMono_of_apply_neutral hPM (CValMono_of_strList hL) hPNeu ha4⟩
  | strCtor h1 _ h3 h4 _ ihL ihA =>
    intro ps sc u p _; exact .strCtor h1 (ihL ps sc u p trivial) h3 h4 (ihA ps sc u p trivial)
  | stringIO h1 h2 => intro _ _ _ _ _; exact .stringIO h1 h2
  | stringFullSchema h1 h2 h3 => intro _ _ _ _ _; exact .stringFullSchema h1 h2 h3
  | stringFull h1 h2 h3 hd_str hparams hsafe hL h5 h6 happ _ hdir1 hdir2 ihL ihA ihV ihD1 ihD2 =>
    intro ps sc u p hok
    have holM : CValMono _ := CValMono_of_named h6 (fun _ hlv => by cases hlv)
    rcases h6 with ⟨cls, hfit, rfl⟩
    exact .stringFull h1 h2 h3 hd_str hparams (fun _ => hsafe hok) (ihL ps sc u p hok) h5 ⟨cls, hfit, rfl⟩
      (ihA ps sc u p trivial)
      (ihV ps sc u p ⟨hok, CValMono_of_apply_neutral holM (CValMono_of_strList hL) trivial happ⟩)
      (fun hd => ihD1 hd ps sc u p trivial) (fun hd => ihD2 hd ps sc u p trivial)
  | asNatLit _ ih => intro ps sc u p _; exact .asNatLit (ih ps sc u p trivial)
  | asNatZero _ h2 ih => intro ps sc u p _; exact .asNatZero (ih ps sc u p trivial) h2
  | asNatSucc _ h2 _ ih1 ih2 => intro ps sc u p _; exact .asNatSucc (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial)
  | whnfRefl => intro _ _ _ _ _; exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => intro ps sc u p _; exact .whnfStep (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | stepLocal _ _ h3 ih1 ih2 => intro ps sc u p _; exact .stepLocal (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3
  | stepProj _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .stepProj (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    intro ps sc u p _; exact .stepNative h1 h2 h3 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h6
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    intro ps sc u p _; exact .stepDelta h1 h2 h3 h4 h5 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h14 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p _
    exact .stepIota h1 h2 h3 h4 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      (ih4 ps sc u p trivial) h9 h10 h11 h12 h13 (ih5 ps sc u p trivial) h14 (ih6 ps sc u p trivial) (ih7 ps sc u p trivial)
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .stepQuot h1 h2 h3 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h6
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial) h9
  | iotaPlain => intro _ _ _ _ _; exact .iotaPlain
  | iotaKLike _ ih => intro ps sc u p _; exact .iotaKLike (ih ps sc u p trivial)
  | etaSame => intro _ _ _ _ _; exact .etaSame
  | etaExpand h1 _ ih => intro ps sc u p _; exact .etaExpand h1 (ih ps sc u p trivial)
  | litSame => intro _ _ _ _ _; exact .litSame
  | litNat h1 => intro _ _ _ _ _; exact .litNat h1
  | litStr _ _ ih1 ih2 => intro ps sc u p _; exact .litStr (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | checkK => intro _ _ _ _ _; exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .checkPositive (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      h4 h5 h6 h7 (ih4 ps sc u p trivial) h9 (ih5 ps sc u p trivial)
  | checkFamily _ _ _ hv _ ih1 ih2 ih3 _ ih5 =>
    intro ps sc u p _
    exact .checkFamily (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      (by simpa [Ctx.rescope] using hv) (ih5 ps sc u p trivial)
  | quotPositive h1 h2 h3 _ ih => intro ps sc u p _; exact .quotPositive h1 h2 h3 (ih ps sc u p trivial)
  | quotFamily _ hv _ ih1 _ ih3 =>
    intro ps sc u p _
    exact .quotFamily (ih1 ps sc u p trivial) (by simpa [Ctx.rescope] using hv) (ih3 ps sc u p trivial)
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro ps sc u p _
    exact .kCtor (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3 h4 h5 h6 h7 h8
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
      (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
  | structEta h1 h2 hv _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ _ ihW ihE ihS ihF =>
    intro ps sc u p _
    exact .structEta h1 h2 (by simpa [Ctx.rescope] using hv) (ihW ps sc u p trivial)
      (ihE ps sc u p trivial) h6 h7 h8 h9 h10 h11 h12 h13 (ihS ps sc u p trivial) (ihF ps sc u p trivial)
  | etaNotProp _ ih => intro ps sc u p _; exact .etaNotProp (ih ps sc u p trivial)
  | etaProofOnly _ _ ih1 ih2 => intro ps sc u p _; exact .etaProofOnly (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | etaFieldsDone => intro _ _ _ _ _; exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .etaFieldsNext h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .proofOnly h1 h2 h3 h4 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | fieldsEnd _ h2 ih => intro ps sc u p _; exact .fieldsEnd (ih ps sc u p trivial) h2
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .fieldsStep (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      h5 h6 (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
  | instManyNil => intro _ _ _ _ _; exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .instManyCons (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .majorPremise (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h4 (ih4 ps sc u p trivial)
  | sameFamily _ _ h3 h4 h5 h6 _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .sameFamily (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3 h4 h5 h6 (ih3 ps sc u p trivial)
  | convArgsNil => intro _ _ _ _ _; exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convArgsCons (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (ih3 ps sc u p trivial)
  | convRefl => intro _ _ _ _ _; exact .convRefl
  | convCong _ ih => intro ps sc u p _; exact .convCong (ih ps sc u p trivial)
  | convStepL _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convStepL (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convStepR _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convStepR (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convWhnfL _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convWhnfL (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convWhnfR _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convWhnfR (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro ps sc u p _
    exact .convLam (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) h5 h6 h7 h8
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial) (ih7 ps sc u p trivial)
      (fun hd => ih8 hd ps sc u p trivial) (fun hd => ih9 hd ps sc u p trivial)
  | bodiesTyped h1 h2 _ _ _ _ ih3 ih4 =>
    intro ps sc u p _
    exact .bodiesTyped (by simpa [Ctx.rescope] using h1) (by simpa [Ctx.rescope] using h2)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial)
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .convPi h1 h2 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) h7 h8 h9 h10
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .convPiUnused h1 h2 h3 h4 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial)
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | convNeutral h1 _ ih => intro ps sc u p _; exact .convNeutral h1 (ih ps sc u p trivial)
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .convProof h1 h2 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      (fun hd => ih4 hd ps sc u p trivial) (fun hd => ih5 hd ps sc u p trivial)
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ hf1 hf2 _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 _ _ ih9 ih10 ih11 ih12 =>
    intro ps sc u p _
    exact .convEta (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
      (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
      h8 h9 h10 h11 h12 (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
      (by simpa [Ctx.rescope] using hf1) (by simpa [Ctx.rescope] using hf2)
      (fun hd => ih9 hd ps sc u p trivial) (fun hd => ih10 hd ps sc u p trivial)
      (fun hd => ih11 hd ps sc u p trivial) (fun hd => ih12 hd ps sc u p trivial)
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ hf1 hf2 _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 _ _ ih9 ih10 ih11 ih12 =>
    intro ps sc u p _
    exact .convEtaR (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
      (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
      h8 h9 h10 h11 h12 (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
      (by simpa [Ctx.rescope] using hf1) (by simpa [Ctx.rescope] using hf2)
      (fun hd => ih9 hd ps sc u p trivial) (fun hd => ih10 hd ps sc u p trivial)
      (fun hd => ih11 hd ps sc u p trivial) (fun hd => ih12 hd ps sc u p trivial)
  | convNatL h1 _ ih => intro ps sc u p _; exact .convNatL h1 (ih ps sc u p trivial)
  | convNatR h1 _ ih => intro ps sc u p _; exact .convNatR h1 (ih ps sc u p trivial)
  | convStrL _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .convStrL (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | convStrR _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .convStrR (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | convStructEta _ ih => intro ps sc u p _; exact .convStructEta (ih ps sc u p trivial)
  | convStructEtaR _ ih => intro ps sc u p _; exact .convStructEtaR (ih ps sc u p trivial)
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .convUnit h1 h2 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h5 h6 h7 h8 h9 h10 h11
      (ih3 ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) (fun hd => ih5 hd ps sc u p trivial)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .etaConv h1 h2 h3 h4 h5 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) (ih5 ps sc u p trivial)
  | etaConvFieldsNil => intro _ _ _ _ _; exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .etaConvFieldsCons (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (ih4 ps sc u p trivial)
  | spinesNil => intro _ _ _ _ _; exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .spinesApp (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | spinesProof _ h2 _ ih1 ih2 =>
    intro ps sc u p _; exact .spinesProof (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial)
  | spinesAbsent _ h2 h3 ih => intro ps sc u p _; exact .spinesAbsent (ih ps sc u p trivial) h2 h3
  | sigArg h1 _ _ ih1 ih2 => intro ps sc u p _; exact .sigArg h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    intro ps sc u p _; exact .teleHere (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .teleNext h1 (ih1 ps sc u p trivial) h3 (ih2 ps sc u p trivial) h5 h6
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
  | congRefl => intro _ _ _ _ _; exact .congRefl
  | congClosure h1 => intro _ _ _ _ _; exact .congClosure h1
  | congNeutral h1 _ ih => intro ps sc u p _; exact .congNeutral h1 (ih ps sc u p trivial)
  | congArgsNil => intro _ _ _ _ _; exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .congArgsCons (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (ih3 ps sc u p trivial)
  | congBodyRefl => intro _ _ _ _ _; exact .congBodyRefl
  | congBodyClosure h1 => intro _ _ _ _ _; exact .congBodyClosure h1
  | congBodyNeutral h1 _ ih => intro ps sc u p _; exact .congBodyNeutral h1 (ih ps sc u p trivial)
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .congBodyLam (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) h5 h6 h7 h8
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | congBodyPi _ ih => intro ps sc u p _; exact .congBodyPi (ih ps sc u p trivial)
  | domLam _ ih => intro ps sc u p _; exact .domLam (ih ps sc u p trivial)
  | domPi _ ih => intro ps sc u p _; exact .domPi (ih ps sc u p trivial)
  | domLamType => intro _ _ _ _ _; exact .domLamType
  | constType h1 h2 h3 _ ih => intro ps sc u p _; exact .constType h1 h2 h3 (ih ps sc u p trivial)
  | headRigid => intro _ _ _ _ _; exact .headRigid
  | headLoc => intro _ _ _ _ _; exact .headLoc
  | @headConst Δ g n us c d T h1 h2 hgate _ ih =>
    intro ps sc u p hok
    refine .headConst h1 h2 ?_ (ih ps sc u p trivial)
    intro hg; subst hg
    rcases hok with ⟨hu, hm⟩
    cases hm with
    | const hus =>
      exact ⟨fun _ => (hgate rfl).1 hu, fun lv hlv => Lvl.allowedIn_of_nil (hus lv hlv)⟩
  | @headProj Δ g owner field recv st τ _ _ ihV ihP =>
    intro ps sc u p hok
    cases g with
    | io => exact .headProj (ihV ps sc u p trivial) (ihP ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | proj hr => exact .headProj (ihV ps sc u p ⟨hu, hr⟩) (ihP ps sc u p trivial)
  | inferBound h1 h2 _ ih => intro ps sc u p _; exact .inferBound h1 h2 (ih ps sc u p trivial)
  | inferFree h1 h2 => intro _ _ _ _ _; exact .inferFree h1 h2
  | @inferSort Δ g σ e j u0 h1 h2 hgate =>
    intro ps sc u p hok
    refine .inferSort h1 h2 ?_
    intro hg; subst hg
    rcases hok with ⟨_, hm⟩
    cases hm with
    | sort h1' h2' hall huses =>
      rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
      refine ⟨Lvl.allowedIn_under_of_nil hall, fun _ => ?_⟩
      have hmono : ∀ {l ps₁}, W.LevelUsesOnly l ps₁ → (∀ q ∈ ps₁, q ∈ ps) → W.LevelUsesOnly l ps := by
        intro l ps₁ h hsub
        induction h with
        | zero hz => exact .zero hz
        | param hp hm => exact .param hp (hsub _ hm)
        | succ hs _ ih => exact .succ hs (ih hsub)
        | max hm _ _ ih1 ih2 => exact .max hm (ih1 hsub) (ih2 hsub)
        | imax hm _ _ ih1 ih2 => exact .imax hm (ih1 hsub) (ih2 hsub)
      exact hmono huses (fun _ hx => by cases hx)
    | _ => simp_all
  | @inferConst Δ g σ e n us ls d T h1 h2 h3 h4 hgate _ ih =>
    intro ps sc u p hok
    refine .inferConst h1 h2 h3 h4 ?_ (ih ps sc u p trivial)
    intro hg; subst hg
    rcases hok with ⟨hu, hm⟩
    cases hm with
    | const h1' h2' hall huses =>
      rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
      refine ⟨fun _ => (hgate rfl).1 hu, fun lv hlv => ?_, fun _ j hj => ?_⟩
      · obtain ⟨lv0, hmem, rfl⟩ := List.mem_map.mp hlv
        exact Lvl.allowedIn_under_of_nil (hall lv0 hmem)
      · have hmono : ∀ {l ps₁}, W.LevelUsesOnly l ps₁ → (∀ q ∈ ps₁, q ∈ ps) → W.LevelUsesOnly l ps := by
          intro l ps₁ h hsub
          induction h with
          | zero hz => exact .zero hz
          | param hp hm => exact .param hp (hsub _ hm)
          | succ hs _ ih => exact .succ hs (ih hsub)
          | max hm _ _ ih1 ih2 => exact .max hm (ih1 hsub) (ih2 hsub)
          | imax hm _ _ ih1 ih2 => exact .imax hm (ih1 hsub) (ih2 hsub)
        exact hmono (huses j hj) (fun _ hx => by cases hx)
    | _ => simp_all
  | inferNat h1 h2 h3 => intro _ _ _ _ _; exact .inferNat h1 h2 h3
  | @inferStr Δ g σ e s τ h1 _ ih =>
    intro ps sc u p hok
    cases g with
    | io => exact .inferStr h1 (ih ps sc u p trivial)
    | full => exact .inferStr h1 (ih ps sc u p hok.1)
  | appIOUses h1 _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .appIOUses h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h4 h5
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .appIOAvoids h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h4 h5 (ih3 ps sc u p trivial)
  | appFullUses h1 _ _ h4 _ _ _ _ h9 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | app h1' hmf hma =>
      rw [h1] at h1'; cases h1'
      exact .appFullUses h1 (ih1 ps sc u p ⟨hu, hmf⟩) (ih2 ps sc u p trivial) h4
        (ih3 ps sc u p trivial) (ih4 ps sc u p ⟨hu, hma⟩)
        (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial) h9
        (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
    | _ => simp_all
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | app h1' hmf hma =>
      rw [h1] at h1'; cases h1'
      exact .appFullAvoids h1 (ih1 ps sc u p ⟨hu, hmf⟩) (ih2 ps sc u p trivial) h4
        (ih3 ps sc u p trivial) (ih4 ps sc u p ⟨hu, hma⟩)
        (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial) h9
        (ih7 ps sc u p trivial)
    | _ => simp_all
  | lamIO h1 _ h3 h4 ih => intro ps sc u p _; exact .lamIO h1 (ih ps sc u p trivial) h3 h4
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | lam h1' hmd hmb =>
      rw [h1] at h1'; cases h1'
      exact .lamFull h1 (ih1 ps sc u p ⟨hu, hmd⟩) (ih2 ps sc u p trivial)
        (ih3 ps sc u p trivial) h5 h6 (ih4 ps sc u p ⟨hu, hmb⟩) h8 h9
    | _ => simp_all
  | @inferPi Δ g σ e dom body dt u₁ d k bt u₂ h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p hok
    cases g with
    | io =>
      exact .inferPi h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
        h5 h6 (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | pi h1' hmd hmb =>
        rw [h1] at h1'; cases h1'
        exact .inferPi h1 (ih1 ps sc u p ⟨hu, hmd⟩) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
          h5 h6 (ih4 ps sc u p ⟨hu, hmb⟩) (ih5 ps sc u p trivial)
      | _ => simp_all
  | letIO h1 _ _ ih1 ih2 => intro ps sc u p _; exact .letIO h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | letE h1' hmt hmv hmb =>
      rw [h1] at h1'; cases h1'
      exact .letFull h1 (ih1 ps sc u p ⟨hu, hmt⟩) (ih2 ps sc u p trivial)
        (ih3 ps sc u p ⟨hu, hmv⟩) (ih4 ps sc u p trivial)
        (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
        (ih7 ps sc u p trivial) (ih8 ps sc u p ⟨hu, hmb⟩)
    | _ => simp_all
  | @inferProj Δ g σ e n i s st sv τ h1 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p hok
    cases g with
    | io => exact .inferProj h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | proj h1' hms =>
        rw [h1] at h1'; cases h1'
        exact .inferProj h1 (ih1 ps sc u p ⟨hu, hms⟩) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      | _ => simp_all
  | ioOfFull hf _ => intro ps sc u p _; exact .ioOfFull (by simpa [Ctx.rescope] using hf)
  | vSortIO => intro _ _ _ _ _; exact .vSortIO
  | vSortFull _ =>
    intro ps sc u p ⟨_, hm⟩
    cases hm with | sort hu => exact .vSortFull (Lvl.allowedIn_of_nil hu)
  | vNat h1 h2 => intro _ _ _ _ _; exact .vNat h1 h2
  | @vStr Δ g e τ _ ih =>
    intro ps sc u p hok
    cases g with
    | io => exact .vStr (ih ps sc u p trivial)
    | full => exact .vStr (ih ps sc u p hok.1)
  | vLamIO _ ih => intro ps sc u p _; exact .vLamIO (ih ps sc u p trivial)
  | vLamFull => intro _ _ _ _ ⟨_, hm⟩; cases hm
  | vPiIO h1 _ ih => intro ps sc u p _; exact .vPiIO h1 (ih ps sc u p trivial)
  | vPiFull => intro _ _ _ _ ⟨_, hm⟩; cases hm
  | vLamTypeFull => intro _ _ _ _ ⟨_, hm⟩; cases hm
  | @vNeutral Δ g h args T τ _ _ ihH ihS =>
    intro ps sc u p hok
    cases g with
    | io => exact .vNeutral (ihH ps sc u p trivial) (ihS ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | neutral hh hargs =>
        refine .vNeutral (ihH ps sc u p ⟨hu, hh⟩) (ihS ps sc u p ⟨hu, ?_⟩)
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        exact hargs i hi
  | @vtypeVariant Δ g c c' τ htv _ ih =>
    intro ps sc u p hok
    cases g with
    | io => exact .vtypeVariant htv (ih ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      exact .vtypeVariant htv (ih ps sc u p ⟨hu, CValMono_of_tagRel htv hm⟩)
  | vtypeIOOfFull hf _ => intro ps sc u p _; exact .vtypeIOOfFull (by simpa [Ctx.rescope] using hf)
  | spineNil => intro _ _ _ _ _; exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .spineAppIO (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p ⟨hu, hargs⟩
    exact .spineAppFull (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial)
      (ih3 ps sc u p ⟨hu, hargs _ List.mem_cons_self⟩)
      (fun hd => ih4 hd ps sc u p trivial) (fun hd => ih5 hd ps sc u p trivial)
      (ih6 ps sc u p trivial) (ih7 ps sc u p ⟨hu, fun b hb => hargs b (List.mem_cons_of_mem _ hb)⟩)
  | instPi _ ih => intro ps sc u p _; exact .instPi (ih ps sc u p trivial)
  | instLamType _ ih => intro ps sc u p _; exact .instLamType (ih ps sc u p trivial)
  | levelSort _ ih => intro ps sc u p _; exact .levelSort (ih ps sc u p trivial)
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .levelPi (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      h5 h6 (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
  | levelNeutral _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .levelNeutral (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | propSort _ ih => intro ps sc u p _; exact .propSort (ih ps sc u p trivial)
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .propPi (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) h4 h5
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
  | propYes _ _ _ h4 ih1 ih2 ih3 =>
    intro ps sc u p _; exact .propYes (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h4
  | propNo _ _ _ h4 ih1 ih2 ih3 =>
    intro ps sc u p _; exact .propNo (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h4
  | propGuardSkip => intro _ _ _ _ _; exact .propGuardSkip
  | propGuardCheck _ ih => intro ps sc u p _; exact .propGuardCheck (ih ps sc u p trivial)
  | projPropIO => intro _ _ _ _ _; exact .projPropIO
  | projPropDeclared h1 => intro _ _ _ _ _; exact .projPropDeclared h1
  | projPropCheck h1 _ ih => intro ps sc u p _; exact .projPropCheck h1 (ih ps sc u p trivial)
  | projType _ h2 h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .projType (ih1 ps sc u p trivial) h2 h3 h4 h5 (ih2 ps sc u p trivial)
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
      (ih6 ps sc u p trivial) h11 (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
  | projFieldsDone => intro _ _ _ _ _; exact .projFieldsDone
  | projFieldsUses h1 _ h3 h4 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro ps sc u p _
    exact .projFieldsUses h1 (ih1 ps sc u p trivial) h3 h4
      (fun hp => ih2 hp ps sc u p trivial) (fun hp => ih3 hp ps sc u p trivial)
      (ih4 ps sc u p trivial) (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .projFieldsAvoids h1 (ih1 ps sc u p trivial) h3 h4 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p ⟨hu, hmv, _⟩
    exact .checkValueBase (ih1 ps sc u p ⟨hu, hmv⟩) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial)
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    intro ps sc u p ⟨hu, hmv, hmt⟩
    cases hmv with
    | lam h1' _ hmb =>
      rw [h1] at h1'; cases h1'
      cases hmt with
      | pi h2' _ hmtb =>
        rw [h2] at h2'; cases h2'
        exact .checkValueLamSame h1 h2 (ih1 ps sc u p trivial) h4 h5 (ih2 ps sc u p ⟨hu, hmb, hmtb⟩)
      | _ => simp_all
    | _ => simp_all
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p ⟨hu, hmv, hmt⟩
    cases hmv with
    | lam h1' hma hmb =>
      rw [h1] at h1'; cases h1'
      cases hmt with
      | pi h2' _ hmtb =>
        rw [h2] at h2'; cases h2'
        exact .checkValueLamDiff h1 h2 h3 (ih1 ps sc u p ⟨hu, hma⟩) (ih2 ps sc u p trivial)
          (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
          (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
          h10 h11 (ih7 ps sc u p ⟨hu, hmb, hmtb⟩)
      | _ => simp_all
    | _ => simp_all

/-- **Item 4 Pre-Lemma 2 (`ScopeIndependentInferProp`):** pure `ANY_SCOPE` scope-independence
on `Derives` (follows immediately from `derives_rescope_aux`). -/
theorem scopeIndependentInfer {W : World} : ScopeIndependentInferProp W := by
  intro Δ σ e τ ps sc u p hu _ _ hmono hd
  exact derives_rescope_aux hd ps sc u p ⟨hu, hmono⟩

/-! ### 3. Frame Invariance (`RepCFrameProp`) and Context Weakening (`RepCWkProp`) of `RepC` -/

theorem CHeadRep_frame_and_RepC_frame {W : World} {L : LogicalWorld} {d : Nat} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {β₁ β₂ : Nat → Option (Var n)}
    (hagree : ∀ lvl < d, β₁ lvl = β₂ lvl) :
    (∀ {h e}, CHeadRep W L Γ β₁ h e → h.Below d → CHeadRep W L Γ β₂ h e) ∧
    (∀ {v e}, RepC W L Γ β₁ v e → v.Below d → RepC W L Γ β₂ v e) := by
  have mutual_ind :
      ∀ {h e}, CHeadRep W L Γ β₁ h e → h.Below d → CHeadRep W L Γ β₂ h e := by
    intro h e hr hb
    -- Prove both mutually via `CHeadRep.rec` / `RepC.rec`
    exact (by
      refine @CHeadRep.rec W L n Γ β₁
        (fun h e _ => h.Below d → CHeadRep W L Γ β₂ h e)
        (fun v e _ => v.Below d → RepC W L Γ β₂ v e)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h e hr hb
      · intro lvl ty x hβ _ ih hb
        cases hb with
        | rigid hlt hty => exact .rigid (hagree lvl hlt ▸ hβ) (ih hty)
      · intro cname us cls occ rc ls t h1 h2 h3 h4 _
        exact .const h1 h2 h3 h4
      · intro ι η owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec
          h1 h2 h3 h4 hlt h5 _ h6 h7 h8 ih hb
        cases hb with | proj hrb => exact .proj h1 h2 h3 h4 hlt h5 (ih hrb) h6 h7 h8
      · intro u lv h1 _; exact .sort h1
      · intro k t h1 _; exact .nat h1
      · intro e s t h1 h2 _; exact .str h1 h2
      · intro h args h' args' _ hlen _ ihh iha hb
        cases hb with
        | neutral hhb hab =>
          exact .neutral (ihh hhb) hlen (fun i hi => iha i hi (hab _ (List.getElem_mem hi)))
      · intro dom body σ ps₀ hnd₀ k m Ξ ls sub d' b vals h1 h2 h3 _ h5 h6 ih hb
        cases hb with
        | lam hσ =>
          refine .lam vals h1 h2 h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 h6
          cases hσ with
          | @mk s cs hcells =>
            have hc := h3 i hi hsupp
            simp only [CEnv.cell, CEnv.cells] at hc
            cases hget : cs[i]? with
            | none => simp [hget] at hc
            | some opt =>
              simp [hget] at hc; subst hc
              exact hcells _ (List.mem_of_getElem? hget)
      · intro dom body σ ps₀ hnd₀ k m Ξ ls sub d' b vals h1 h2 h3 _ h5 h6 ih hb
        cases hb with
        | pi hσ =>
          refine .pi vals h1 h2 h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 h6
          cases hσ with
          | @mk s cs hcells =>
            have hc := h3 i hi hsupp
            simp only [CEnv.cell, CEnv.cells] at hc
            cases hget : cs[i]? with
            | none => simp [hget] at hc
            | some opt =>
              simp [hget] at hc; subst hc
              exact hcells _ (List.mem_of_getElem? hget)
      · intro dom body σ ps₀ hnd₀ k m' Ξ' ls sub D b B vals _ h1 h2 h3 _ h5 h6 ihd ih hb
        cases hb with
        | lamType hdb hσ =>
          refine .lamType vals (ihd hdb) h1 h2 h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 h6
          cases hσ with
          | @mk s cs hcells =>
            have hc := h3 i hi hsupp
            simp only [CEnv.cell, CEnv.cells] at hc
            cases hget : cs[i]? with
            | none => simp [hget] at hc
            | some opt =>
              simp [hget] at hc; subst hc
              exact hcells _ (List.mem_of_getElem? hget))
  refine ⟨mutual_ind, ?_⟩
  intro v e hr hb
  refine @RepC.rec W L n Γ β₁
    (fun h e _ => h.Below d → CHeadRep W L Γ β₂ h e)
    (fun v e _ => v.Below d → RepC W L Γ β₂ v e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v e hr hb
  · intro lvl ty x hβ _ ih hb
    cases hb with
    | rigid hlt hty => exact .rigid (hagree lvl hlt ▸ hβ) (ih hty)
  · intro cname us cls occ rc ls t h1 h2 h3 h4 _
    exact .const h1 h2 h3 h4
  · intro ι η owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec
      h1 h2 h3 h4 hlt h5 _ h6 h7 h8 ih hb
    cases hb with | proj hrb => exact .proj h1 h2 h3 h4 hlt h5 (ih hrb) h6 h7 h8
  · intro u lv h1 _; exact .sort h1
  · intro k t h1 _; exact .nat h1
  · intro e s t h1 h2 _; exact .str h1 h2
  · intro h args h' args' _ hlen _ ihh iha hb
    cases hb with
    | neutral hhb hab =>
      exact .neutral (ihh hhb) hlen (fun i hi => iha i hi (hab _ (List.getElem_mem hi)))
  · intro dom body σ ps₀ hnd₀ k m Ξ ls sub d' b vals h1 h2 h3 _ h5 h6 ih hb
    cases hb with
    | lam hσ =>
      refine .lam vals h1 h2 h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 h6
      cases hσ with
      | @mk s cs hcells =>
        have hc := h3 i hi hsupp
        simp only [CEnv.cell, CEnv.cells] at hc
        cases hget : cs[i]? with
        | none => simp [hget] at hc
        | some opt =>
          simp [hget] at hc; subst hc
          exact hcells _ (List.mem_of_getElem? hget)
  · intro dom body σ ps₀ hnd₀ k m Ξ ls sub d' b vals h1 h2 h3 _ h5 h6 ih hb
    cases hb with
    | pi hσ =>
      refine .pi vals h1 h2 h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 h6
      cases hσ with
      | @mk s cs hcells =>
        have hc := h3 i hi hsupp
        simp only [CEnv.cell, CEnv.cells] at hc
        cases hget : cs[i]? with
        | none => simp [hget] at hc
        | some opt =>
          simp [hget] at hc; subst hc
          exact hcells _ (List.mem_of_getElem? hget)
  · intro dom body σ ps₀ hnd₀ k m' Ξ' ls sub D b B vals _ h1 h2 h3 _ h5 h6 ihd ih hb
    cases hb with
    | lamType hdb hσ =>
      refine .lamType vals (ihd hdb) h1 h2 h3 (fun i hi hsupp => ih i hi hsupp ?_) h5 h6
      cases hσ with
      | @mk s cs hcells =>
        have hc := h3 i hi hsupp
        simp only [CEnv.cell, CEnv.cells] at hc
        cases hget : cs[i]? with
        | none => simp [hget] at hc
        | some opt =>
          simp [hget] at hc; subst hc
          exact hcells _ (List.mem_of_getElem? hget)

/-- **Item 4 Pre-Lemma 3 (`RepCFrameProp`):** reading a `CVal` with `v.Below d` depends on `β`
only at levels `< d`. -/
theorem repC_frame {W : World} : RepCFrameProp W :=
  fun _ _ _ _ _ _ _ _ hb hagree hr => (CHeadRep_frame_and_RepC_frame hagree).2 hr hb

private theorem canonicalProjTerm_wk {ζ : Sigs} (E : Env ζ) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ηU : Head ζ (.inductive Metalean.Checker.Value.PUnit.sig))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (hi : IsEmpty (Fin (ι.nindices s)))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields)
    (maj : Expr ζ ℓ n) :
    (Metalean.Checker.Value.canonicalProjTerm E η ηU s c hi ls v ps fieldIdx maj).wk =
      Metalean.Checker.Value.canonicalProjTerm E η ηU s c hi ls v (fun p => (ps p).wk) fieldIdx maj.wk := by
  simpa [Expr.wk, Expr.wkFrom] using
    Metalean.Checker.Value.canonicalProjTerm_rename E η ηU s c hi (Ren.wkFrom n) ls v ps fieldIdx maj

private theorem subst_wk_eq {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ k) (sub : Subst ζ ℓ k n) :
    (e.subst sub).wk = e.subst (fun v => (sub v).wk) := by
  rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]
  rfl

private theorem subst_lift_wk_eq {ζ : Sigs} {ℓ k n : Nat} (e : Expr ζ ℓ (k + 1)) (sub : Subst ζ ℓ k n) :
    (e.subst sub.lift).wkFrom n = e.subst (Subst.lift (fun v => (sub v).wk)) := by
  rw [Expr.wkFrom, Expr.subst_rename]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp [Subst.rename, Subst.lift, Ren.wkFrom]
  | cast w =>
    have hw : (w.castSucc : Fin (k + 1)).val < k := w.isLt
    simp only [Subst.rename, Subst.lift, hw, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1
    funext x
    ext
    simp [Ren.comp, Ren.wkFrom, show x.val < n by omega]

private theorem defeq_wk_snoc {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {D₀ D : Expr ζ ℓ n} {e B : Expr ζ ℓ (n + 1)}
    (hty : E[Γ.snoc D₀] ⊢ e : B) :
    E[(Γ.snoc D).snoc D₀.wk] ⊢ e.wkFrom n : B.wkFrom n :=
  Defeq.wkFrom Γ (.snoc .nil D₀) D hty

private theorem applyArgs_wk {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) :
    (applyArgs h args).wk = applyArgs h.wk (args.map Expr.wk) := by
  induction args generalizing h with
  | nil => rfl
  | cons a args ih =>
    have h1 := ih (.app h a)
    change (applyArgs (.app h a) args).wk = applyArgs (Expr.app h a).wk (args.map Expr.wk)
    exact h1

/-- **Item 4 Pre-Lemma 4 (`RepCWkProp`):** extending `Γ` to `Γ.snoc D` and weakening `β` preserves
`RepC`. -/
theorem repC_wk {W : World} : RepCWkProp W := by
  intro L n Γ D β v e hr
  refine @RepC.rec W L n Γ β
    (fun h e _ => CHeadRep W L (Γ.snoc D) (fun lvl => (β lvl).map Fin.castSucc) h e.wk)
    (fun v e _ => RepC W L (Γ.snoc D) (fun lvl => (β lvl).map Fin.castSucc) v e.wk)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v e hr
  · intro lvl ty x hβ _ ih
    have hren : Ren.wkFrom n x = x.castSucc := by
      ext; simp [Ren.wkFrom, show x.val < n by omega]
    have hget : (Γ.snoc D).get x.castSucc = (Γ.get x).wk := by
      simp [Ctx.get, show x.val ≠ n by omega]
    change CHeadRep W L (Γ.snoc D) (fun lvl => (β lvl).map Fin.castSucc) (.rigid lvl ty)
      (.var (Ren.wkFrom n x))
    rw [hren]
    exact .rigid (by simp [hβ]) (hget ▸ ih)
  · intro cname us cls occ rc ls t h1 h2 h3 h4
    exact CHeadRep.const h1 h2 h3 h4
  · intro ι η owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec
      h1 h2 h3 h4 hlt h5 _ h6 h7 h8 ih
    rw [canonicalProjTerm_wk]
    have h6' : L.E[Γ.snoc D] ⊢ recv'.wk : .ind η sSort ls (fun p => (ps_raw p).wk) hi.elim := by
      have hw := Defeq.wk D h6
      have hind : (fun i => Expr.wkFrom n (hi.elim i : Expr L.ζ L.ps.length n)) = hi.elim :=
        funext fun i => hi.elim i
      simpa [Expr.wk, Expr.wkFrom_ind, hind] using hw
    exact .proj h1 h2 h3 h4 hlt h5 ih h6' h7 h8
  · intro u lv h1; exact .sort h1
  · intro k t h1; exact RepC.nat h1
  · intro e s t h1 h2; exact RepC.str h1 h2
  · intro h args h' args' _ hlen _ ihh iha
    rw [applyArgs_wk]
    exact .neutral ihh (by simpa using hlen) (fun i hi => by simpa using iha i hi)
  · intro dom body σ ps₀ hnd₀ k m Ξ ls sub d' b vals h1 h2 h3 _ h5 h6 ih
    have het : Metalean.Checker.Value.EnvTyped L.E (Γ.snoc D) (fun v => (sub v).wk) := fun v =>
      let ⟨T, hT⟩ := h2 v; ⟨T.wk, Defeq.wk D hT⟩
    rw [Expr.wk, Expr.wkFrom_lam (Nat.le_refl n), ← Expr.wk, subst_wk_eq, subst_lift_wk_eq]
    exact RepC.lam vals h1 het h3 (fun i hi hs => ih i hi hs) h5 h6
  · intro dom body σ ps₀ hnd₀ k m Ξ ls sub d' b vals h1 h2 h3 _ h5 h6 ih
    have het : Metalean.Checker.Value.EnvTyped L.E (Γ.snoc D) (fun v => (sub v).wk) := fun v =>
      let ⟨T, hT⟩ := h2 v; ⟨T.wk, Defeq.wk D hT⟩
    rw [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), ← Expr.wk, subst_wk_eq, subst_lift_wk_eq]
    exact RepC.pi vals h1 het h3 (fun i hi hs => ih i hi hs) h5 h6
  · intro dom body σ ps₀ hnd₀ k m' Ξ' ls sub D₀ b B vals _ h1 h2 h3 _ h5 h6 ihd ih
    have het : Metalean.Checker.Value.EnvTyped L.E (Γ.snoc D) (fun v => (sub v).wk) := fun v =>
      let ⟨T, hT⟩ := h2 v; ⟨T.wk, Defeq.wk D hT⟩
    have h6' := defeq_wk_snoc (D := D) h6
    rw [subst_lift_wk_eq] at h6'
    rw [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), ← Expr.wk]
    exact RepC.lamType vals ihd h1 het h3 (fun i hi hs => ih i hi hs) h5 h6'

end Layered.Nbe.Sound
