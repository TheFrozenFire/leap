module

public import Model.Inductive.Exports
public import Model.Inductive.RecFinal

/-!
# The role map and recursor rules of an installed block (milestone 1c §1.2, provenance.md §4)

`blockRoles_safe_shape` is the safe-step shape of co-signed Flag 2a-5 for the role map
`blockRoles` of a safe block.
-/

@[expose] public section

namespace Model

/-! ### The role map of a safe block -/

section RoleShape

open Metalean CategoryTheory Leap.EndStatement

theorem list_lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      simp only [hk, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp hk
      subst hka; subst h
      exact List.mem_cons_self
    | false =>
      simp only [hk] at h
      exact List.mem_cons_of_mem _ (list_lookup_mem h)

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

theorem mem_blockCoords_cases {n : Name}
    {rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))}
    (h : (n, rc) ∈ blockCoords P b syn bev) :
    (∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
      ∃ s : (blockSig P b syn bev).SortIdx, rc = .recr .here s := by
  dsimp only [blockCoords] at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_ofFn, Prod.mk.injEq] at h
  rcases h with ((⟨s, h1, _⟩ | ⟨s, _, c, h1, _⟩) | ⟨s, _, h2⟩) | haux
  · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt, Or.inl h1.symm⟩
  · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt,
      Or.inr ⟨(b.types[s]).ctors[c], List.getElem_mem c.isLt, h1.symm⟩⟩
  · exact Or.inr ⟨_, h2.symm⟩
  · cases h0 : b.types[0]? with
    | none => rw [h0] at haux; cases haux
    | some t0 =>
      rw [h0] at haux
      obtain ⟨a, _, h2⟩ := by simpa [List.mem_ofFn, Prod.mk.injEq] using haux
      exact Or.inr ⟨_, h2.symm⟩

/-- Everything `extendBlock_safe_shape` states about the successor's signature, role map and rows,
for the role map `blockRoles` of a safe block. -/
theorem blockRoles_safe_shape {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let ι := blockSig P b syn bev
    let ρ' := blockRoles P b syn bev
    Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) ∧
    ι.nparams = b.params ∧
    (∃ d, ρ'.indDecor Head.here = some d) ∧
    (∃ hs : b.types.length = ι.nsorts,
      ∀ i : Fin b.types.length,
        let t := b.types[i]
        let s : Fin ι.nsorts := i.cast hs
        ρ'.coord t.sig.name = some (.ind Head.here s) ∧
        ι.nindices s = t.indices ∧
        ρ'.coord (.str t.sig.name "rec") = some (.recr Head.here (.inl s)) ∧
        (∃ r ∈ rs, r.name = t.sig.name ∧ r.params = t.sig.params ∧ r.type = t.sig.type ∧
          r.unsafeFlag = false ∧ r.partialFlag = false) ∧
        ∃ hc : t.ctors.length = ι.nctors s,
          ∀ j : Fin t.ctors.length,
            let c := t.ctors[j]
            ρ'.coord c.sig.name = some (.ctor Head.here s (j.cast hc)) ∧
            ι.allCtorArity (.inl s) (j.cast hc) = c.fields ∧
            ∃ r ∈ rs, r.name = c.sig.name ∧ r.params = c.sig.params ∧ r.type = c.sig.type ∧
              r.unsafeFlag = false ∧ r.partialFlag = false) ∧
    (∀ t₀, b.types.head? = some t₀ → ∀ a : Fin ι.nnested,
      ρ'.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr Head.here (.inr a))) ∧
    (∀ n rc, ρ'.coord n = some rc →
      (∃ rc₀, P.ρ.coord n = some rc₀ ∧ rc = rc₀.map (Sigs.Prefix.step .refl)) ∨
      (n ∈ rs.map (·.name) ∧
        ((∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
         ∃ s : ι.SortIdx, rc = .recr Head.here s))) := by
  intro ι ρ'
  have hnames := blockRowNames_eq_rs_map hlay
  have hflags : ∀ r ∈ rs, r.unsafeFlag = false ∧ r.partialFlag = false := hlay.2.2.2.2.2.2.2.2.1
  have hformRs := hlay.2.2.2.2.2.2.2.2.2.2.1
  have hctorRs := hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hprimF := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpubOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨blockRoles_extends P b syn bev, bev.np_eq, ⟨_, rfl⟩, ⟨rfl, fun i => ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, rfl, fun j => ⟨?_, ?_, ?_⟩⟩
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · change bev.fe.nidx (Fin.castAdd syn.registry.length i) = (b.types[i]).indices
      rw [bev.dims_idx]
      exact (hprimF i).1
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)
    · obtain ⟨r, hr, hsig, _⟩ := hformRs i
      have hmem := List.mem_of_getElem? hr
      exact ⟨r, hmem, hsig.1.symm, hsig.2.1.symm, hsig.2.2.symm, hflags r hmem⟩
    · apply blockRoles_coord_of_mem P b syn bev hlay
      dsimp only [blockCoords]
      simp only [List.mem_append, List.mem_ofFn, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inr ⟨i, List.mem_finRange i, j, rfl⟩))
    · let ev := bev.ctor (Fin.castAdd syn.registry.length i) (j.cast (bev.dims_prim_ctors i))
      change ev.ordFields.length + ev.recFields.length = ((b.types[i]).ctors[j]).fields
      rw [ev.ordFields_add_recFields, ← bev.nf_eq i j, bev.dims_pub i j]
      exact ((hpubOpen i j).2.2.1).symm
    · have hic : (b.types[i], (b.types[i]).ctors[j]) ∈
          b.types.flatMap fun i => i.ctors.map (i, ·) := by
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨b.types[i], List.getElem_mem i.isLt, _, List.getElem_mem j.isLt, rfl⟩
      obtain ⟨r, hr, hsig, _⟩ := forall₂_mem_left hctorRs hic
      have hmem := List.mem_of_mem_drop (List.mem_of_mem_take hr)
      exact ⟨r, hmem, hsig.1.symm, hsig.2.1.symm, hsig.2.2.symm, hflags r hmem⟩
  · intro t₀ h0 a
    apply blockRoles_coord_of_mem P b syn bev hlay
    have h0' : b.types[0]? = some t₀ := by rw [← List.head?_eq_getElem?]; exact h0
    dsimp only [blockCoords]
    simp only [List.mem_append, h0', List.mem_ofFn]
    exact Or.inr ⟨a, rfl⟩
  · intro n rc hc
    cases hb : blockBind P b syn bev n with
    | none =>
      left
      simp only [ρ', blockRoles, Roles.snocInd, hb, Option.orElse] at hc
      obtain ⟨rc₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact ⟨rc₀, h₀, rfl⟩
    | some rc' =>
      have hc' : rc' = rc := by
        simp only [ρ', blockRoles, Roles.snocInd, hb, Option.orElse, Option.some.injEq] at hc
        exact hc
      subst hc'
      have hmem := list_lookup_mem hb
      right
      refine ⟨?_, mem_blockCoords_cases P b syn bev hmem⟩
      rw [hnames, ← blockCoords_map_fst P b syn bev]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩

end RoleShape

/-! ### The installed recursor row of a recursor coordinate -/

section RecursorRow

open Metalean CategoryTheory Leap.EndStatement

/-- The row at recursor position `j` of a safe block carries the recursor coordinate of member `j`. -/
theorem blockRoles_coord_recRow (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (j : Fin (memberCountT b syn.registry))
    {r : Row} (hr : rs[b.types.length + totalCtorsT b + j.val]? = some r) :
    (blockRoles P b syn bev).coord r.name =
      some (.recr .here (toSortIdx b.types.length syn.registry.length j)) := by
  have h0 : 0 < b.types.length := List.length_pos_of_ne_nil hlay.1
  have hn := congrArg (fun l => l[j.val]?) (blockLayoutPos_recNames hlay h0)
  simp only [List.getElem?_map, List.getElem?_drop, hr, Option.map_some] at hn
  by_cases hj : j.val < b.types.length
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_ofFn, dif_pos hj] at hn
    rw [Option.some.inj hn]
    have ht : toSortIdx b.types.length syn.registry.length j = .inl ⟨j.val, hj⟩ := by
      simp [toSortIdx, hj]
    rw [ht]
    exact blockRoles_coord_primRec P b syn bev hlay ⟨j.val, hj⟩
  · have ha : j.val - b.types.length < syn.registry.length := by
      have := j.isLt; dsimp [memberCountT] at this; omega
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_ofFn] at hn
    simp only [List.length_ofFn] at hn
    rw [dif_pos ha] at hn
    rw [Option.some.inj hn]
    have ht : toSortIdx b.types.length syn.registry.length j = .inr ⟨j.val - b.types.length, ha⟩ := by
      simp [toSortIdx, hj]
    rw [ht]
    exact blockRoles_coord_auxRec P b syn bev hlay h0 ⟨j.val - b.types.length, ha⟩

end RecursorRow

/-! ### Rule skeletons: abstraction, `toTerm?`, `peelLams`/`appSpine`, and `LvlMapEq` -/

section RuleSkeleton

variable {Hd : Type}

theorem OpenTermH.abstractRev_app (xs : List Nat) (d : Nat) (f a : OpenTermH Hd) :
    (OpenTermH.app f a).abstractRev xs d = .app (f.abstractRev xs d) (a.abstractRev xs d) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp only [OpenTermH.abstractRev, ih d, OpenTermH.abstractAt_app]

theorem OpenTermH.abstractRev_apps (xs : List Nat) (d : Nat) :
    ∀ (ys : List (OpenTermH Hd)) (f : OpenTermH Hd),
      (f.apps ys).abstractRev xs d = (f.abstractRev xs d).apps (ys.map (·.abstractRev xs d))
  | [], _ => rfl
  | y :: ys, f => by
    change ((OpenTermH.app f y).apps ys).abstractRev xs d = _
    rw [OpenTermH.abstractRev_apps xs d ys (.app f y), OpenTermH.abstractRev_app]
    rfl

theorem OpenTermH.abstractRev_bound (xs : List Nat) (d k : Nat) :
    (OpenTermH.bound (Hd := Hd) k).abstractRev xs d = .bound k := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp only [OpenTermH.abstractRev, ih d]; rfl

theorem OpenTermH.abstractRev_const (xs : List Nat) (d : Nat) (h : Hd) (us : List ULevel) :
    (OpenTermH.const h us).abstractRev xs d = .const h us := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp only [OpenTermH.abstractRev, ih d]; rfl

theorem OpenTermH.abstractAt_free (x d j : Nat) :
    (OpenTermH.free (Hd := Hd) j).abstractAt x d = if j = x then .bound d else .free j := rfl

theorem OpenTermH.abstractRev_free_not_mem {xs : List Nat} (d : Nat) {j : Nat} (hj : j ∉ xs) :
    (OpenTermH.free (Hd := Hd) j).abstractRev xs d = .free j := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hj
    simp only [OpenTermH.abstractRev, ih d hj.2, OpenTermH.abstractAt_free, hj.1, ↓reduceIte]

theorem OpenTermH.abstractRev_free_getElem {xs : List Nat} (hnd : xs.Nodup) (d : Nat)
    (i : Nat) (hi : i < xs.length) :
    (OpenTermH.free (Hd := Hd) (xs[i]'hi)).abstractRev xs d = .bound (d + (xs.length - 1 - i)) := by
  induction xs generalizing i d with
  | nil => cases hi
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, OpenTermH.abstractRev,
        OpenTermH.abstractRev_free_not_mem d hnd.1, OpenTermH.abstractAt_free, ↓reduceIte,
        List.length_cons]
      first | rfl | (congr 1; omega)
    | succ i =>
      have hi' : i < xs.length := by simp at hi; omega
      simp only [List.getElem_cons_succ, OpenTermH.abstractRev, ih hnd.2 d i hi']
      rw [show (x :: xs).length - 1 - (i + 1) = xs.length - 1 - i by simp; omega]
      rfl

/-- Peeling `k` leading lambdas commutes with `toTerm?`. -/
theorem peelLams_of_hasLeadBinders :
    ∀ (k : Nat) {t body : GenTerm} {t' : Term},
      OpenTermH.hasLeadBinders true k t body → t.toTerm? = some t' →
      ∃ doms body', peelLams k t' = some (doms, body') ∧ body.toTerm? = some body'
  | 0, t, body, t', h, ht => by
    cases h
    exact ⟨[], t', rfl, ht⟩
  | k + 1, t, body, t', h, ht => by
    obtain ⟨A, B, hAB, hB⟩ := h
    simp only [↓reduceIte] at hAB
    subst hAB
    simp only [GenTerm.toTerm?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨A', _, B', hB', rfl⟩ := ht
    obtain ⟨doms, body', hp, hb⟩ := peelLams_of_hasLeadBinders k hB hB'
    exact ⟨A' :: doms, body', by simp [peelLams, hp], hb⟩

theorem genTerm_toTerm?_apps_inv :
    ∀ (xs : List GenTerm) (f : GenTerm) {t : Term}, GenTerm.toTerm? (f.apps xs) = some t →
      ∃ f' xs', f.toTerm? = some f' ∧ xs.mapM GenTerm.toTerm? = some xs' ∧ t = xs'.foldl Term.app f'
  | [], f, t, h => ⟨t, [], h, rfl, rfl⟩
  | x :: xs, f, t, h => by
    obtain ⟨fx', xs', hfx, hxs, rfl⟩ := genTerm_toTerm?_apps_inv xs (.app f x) h
    simp only [GenTerm.toTerm?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hfx
    obtain ⟨f', hf, x', hx, rfl⟩ := hfx
    exact ⟨f', x' :: xs', hf, by simp [hx, hxs], rfl⟩

theorem Term.appSpine_foldl :
    ∀ (xs : List Term) (f : Term), Term.appSpine (xs.foldl Term.app f) =
      ((Term.appSpine f).1, (Term.appSpine f).2 ++ xs)
  | [], f => by simp
  | x :: xs, f => by
    rw [List.foldl_cons, Term.appSpine_foldl xs (.app f x)]
    simp [Term.appSpine]

theorem Term.appSpine_of_not_app {f : Term} (hf : ∀ g a, f ≠ .app g a) :
    Term.appSpine f = (f, []) := by
  cases f with
  | app g a => exact absurd rfl (hf g a)
  | _ => rfl

/-- The spine of the `toTerm?` image of an application. -/
theorem appSpine_of_toTerm?_apps {f : GenTerm} (xs : List GenTerm) {t : Term}
    (h : GenTerm.toTerm? (f.apps xs) = some t) :
    ∃ f' xs', f.toTerm? = some f' ∧ xs.mapM GenTerm.toTerm? = some xs' ∧
      Term.appSpine t = ((Term.appSpine f').1, (Term.appSpine f').2 ++ xs') := by
  obtain ⟨f', xs', hf', hxs, rfl⟩ := genTerm_toTerm?_apps_inv xs f h
  exact ⟨f', xs', hf', hxs, Term.appSpine_foldl xs' f'⟩

/-! #### Transport along `LvlMapEq` -/

theorem lvlMapEq_peelLams :
    ∀ (k : Nat) {t u : Term} {doms : List Term} {b : Term},
      OpenTermH.LvlMapEq t.toOpen u.toOpen → peelLams k t = some (doms, b) →
      ∃ doms' b', peelLams k u = some (doms', b') ∧ OpenTermH.LvlMapEq b.toOpen b'.toOpen
  | 0, t, u, doms, b, h, hp => by
    simp only [peelLams, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨[], u, rfl, h⟩
  | k + 1, t, u, doms, b, h, hp => by
    cases t with
    | lam A B =>
      cases u with
      | lam A' B' =>
        cases h with
        | lam _ hB =>
          simp only [peelLams, Option.map_eq_some_iff] at hp
          obtain ⟨⟨doms₀, b₀⟩, hp₀, heq⟩ := hp
          simp only [Prod.mk.injEq] at heq
          obtain ⟨-, rfl⟩ := heq
          obtain ⟨doms', b', hp', hb'⟩ := lvlMapEq_peelLams k hB hp₀
          exact ⟨A' :: doms', b', by simp [peelLams, hp'], hb'⟩
      | _ => cases h
    | _ => simp [peelLams] at hp

theorem lvlMapEq_appSpine :
    ∀ {t u : Term}, OpenTermH.LvlMapEq t.toOpen u.toOpen →
      OpenTermH.LvlMapEq (Term.appSpine t).1.toOpen (Term.appSpine u).1.toOpen ∧
      List.Forall₂ (fun a a' : Term => OpenTermH.LvlMapEq a.toOpen a'.toOpen)
        (Term.appSpine t).2 (Term.appSpine u).2
  | .app f a, u, h => by
    cases u with
    | app f' a' =>
      cases h with
      | app hf ha =>
        obtain ⟨h1, h2⟩ := lvlMapEq_appSpine hf
        refine ⟨by simpa [Term.appSpine] using h1, ?_⟩
        simp only [Term.appSpine]
        exact List.rel_append h2 (List.Forall₂.cons ha List.Forall₂.nil)
    | _ => cases h
  | .bound _, u, h | .free _, u, h | .sort _, u, h | .const _ _, u, h | .lam _ _, u, h
  | .pi _ _, u, h | .letE _ _ _, u, h | .proj _ _ _, u, h | .natLit _, u, h | .strLit _, u, h => by
    cases u <;> cases h <;> simp only [Term.appSpine, Term.toOpen] <;> first | exact ⟨by assumption, .nil⟩ | exact ⟨by constructor <;> assumption, .nil⟩ | exact ⟨.bound, .nil⟩ | exact ⟨.free, .nil⟩ | exact ⟨.natLit, .nil⟩ | exact ⟨.strLit, .nil⟩ | (constructor <;> first | constructor <;> assumption | constructor)

theorem lvlMapEq_bound_inv {i : Nat} {u : Term}
    (h : OpenTermH.LvlMapEq (Term.bound i).toOpen u.toOpen) : u = .bound i := by
  cases u <;> cases h; rfl

theorem lvlMapEq_const_inv {n : Name} {ls : List ULevel} {u : Term}
    (h : OpenTermH.LvlMapEq (Term.const n ls).toOpen u.toOpen) : ∃ ls', u = .const n ls' := by
  cases u <;> cases h; exact ⟨_, rfl⟩

/-! #### `HasConst` along subterm positions -/

theorem Term.hasConst_of_peelLams :
    ∀ (k : Nat) {t : Term} {doms : List Term} {b : Term} {n : Name} {ls : List ULevel},
      peelLams k t = some (doms, b) → b.HasConst n ls → t.HasConst n ls
  | 0, t, doms, b, n, ls, hp, hb => by
    simp only [peelLams, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hb
  | k + 1, .lam A B, doms, b, n, ls, hp, hb => by
    simp only [peelLams, Option.map_eq_some_iff] at hp
    obtain ⟨⟨doms₀, b₀⟩, hp₀, heq⟩ := hp
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    exact Or.inr (Term.hasConst_of_peelLams k hp₀ hb)
  | _ + 1, .bound _, _, _, _, _, hp, _ | _ + 1, .free _, _, _, _, _, hp, _
  | _ + 1, .sort _, _, _, _, _, hp, _ | _ + 1, .const _ _, _, _, _, _, hp, _
  | _ + 1, .app _ _, _, _, _, _, hp, _ | _ + 1, .pi _ _, _, _, _, _, hp, _
  | _ + 1, .letE _ _ _, _, _, _, _, hp, _ | _ + 1, .proj _ _ _, _, _, _, _, hp, _
  | _ + 1, .natLit _, _, _, _, _, hp, _ | _ + 1, .strLit _, _, _, _, _, hp, _ => by
    simp [peelLams] at hp

theorem Term.hasConst_of_appSpine_head :
    ∀ {t : Term} {n : Name} {ls : List ULevel},
      (Term.appSpine t).1.HasConst n ls → t.HasConst n ls
  | .app f a, n, ls, h => Or.inl (Term.hasConst_of_appSpine_head (by simpa [Term.appSpine] using h))
  | .bound _, _, _, h | .free _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h
  | .lam _ _, _, _, h | .pi _ _, _, _, h | .letE _ _ _, _, _, h | .proj _ _ _, _, _, h
  | .natLit _, _, _, h | .strLit _, _, _, h => h

theorem Term.hasConst_of_appSpine_arg :
    ∀ {t : Term} {a : Term} {n : Name} {ls : List ULevel},
      a ∈ (Term.appSpine t).2 → a.HasConst n ls → t.HasConst n ls
  | .app f x, a, n, ls, ha, h => by
    simp only [Term.appSpine, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact Or.inl (Term.hasConst_of_appSpine_arg ha h)
    · exact Or.inr h
  | .bound _, _, _, _, ha, _ | .free _, _, _, _, ha, _ | .sort _, _, _, _, ha, _
  | .const _ _, _, _, _, ha, _ | .lam _ _, _, _, _, ha, _ | .pi _ _, _, _, _, ha, _
  | .letE _ _ _, _, _, _, ha, _ | .proj _ _ _, _, _, _, ha, _ | .natLit _, _, _, _, ha, _
  | .strLit _, _, _, _, ha, _ => by simp [Term.appSpine] at ha

end RuleSkeleton

end Model
