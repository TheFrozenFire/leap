module

public import Proof.Native.Restriction

@[expose] public section

open ConLeche

namespace Kernel.Proof.Native

/-- A fresh numeric suffix larger than every numeric final component in a
finite list of occupied names. It places copies of fixed support templates;
it does not select or alter the version's template data. -/
def supportSuffix : List Name → Nat
  | [] => 0
  | .num _ k :: names => max (k + 1) (supportSuffix names)
  | _ :: names => supportSuffix names

private theorem numeric_suffix_bound {names : List Name} {p : Name} {k : Nat}
    (hm : .num p k ∈ names) : k < supportSuffix names := by
  induction names with
  | nil => cases hm
  | cons n ns ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst n
      simp only [supportSuffix]
      omega
    · have hi := ih h
      cases n <;> simp only [supportSuffix] <;> omega

/-- Appending the chosen suffix yields a name outside the occupied set,
even if an input uses the same textual prefix as the support templates. -/
theorem support_copy_fresh (occupied : List Name) (n : Name) :
    .num n (supportSuffix occupied) ∉ occupied := by
  intro hm
  have := numeric_suffix_bound hm
  omega

/-- The placement of fixed version-specific support names. Names in the
matched package remain fixed. Every other name receives a fresh numeric
suffix chosen against both the actual names and the fixed package names. -/
noncomputable def supportPlacement (actual kept : List Name) (n : Name) : Name :=
  if n ∈ kept then n else .num n (supportSuffix (actual ++ kept))

/-- The copied support cannot clash with an actual declaration outside the
matched package. This handles an incompatible same-name actual declaration
by giving the fixed support template a separate name. -/
theorem supportPlacement_fresh (actual kept : List Name) {n : Name} (hn : n ∉ kept) :
    supportPlacement actual kept n ∉ actual := by
  simp only [supportPlacement, ite_eq_right hn]
  exact fun hm => support_copy_fresh (actual ++ kept) n (List.mem_append_left _ hm)

/-- Matched package names keep their actual meanings and identifiers. -/
theorem supportPlacement_kept (actual kept : List Name) {n : Name} (hn : n ∈ kept) :
    supportPlacement actual kept n = n := by simp only [supportPlacement, ite_eq_left hn]

/-- Fresh placement preserves distinct source names, including when one name
belongs to the actual matched package and the other is copied support. -/
theorem supportPlacement_injective (actual kept : List Name) :
    Function.Injective (supportPlacement actual kept) := by
  classical
  intro a b hab
  by_cases ha : a ∈ kept <;> by_cases hb : b ∈ kept
  · simpa only [supportPlacement, ite_eq_left ha, ite_eq_left hb] using hab
  · simp only [supportPlacement, ite_eq_left ha, ite_eq_right hb] at hab
    exact False.elim (support_copy_fresh (actual ++ kept) b
      (hab ▸ List.mem_append_right actual ha))
  · simp only [supportPlacement, ite_eq_right ha, ite_eq_left hb] at hab
    exact False.elim (support_copy_fresh (actual ++ kept) a
      (hab.symm ▸ List.mem_append_right actual hb))
  · simp only [supportPlacement, ite_eq_right ha, ite_eq_right hb, Name.num.injEq] at hab
    exact hab.1

/-- Renaming the free constant and projection names of a support template.
Universe parameter names remain locally bound names. Literal constructor
names require the separate literal-pin agreement of the placement. -/
def renameSupportExpr (place : Name → Name) : Expr → Expr
  | .const n us => .const (place n) us
  | .proj n i e => .proj (place n) i (renameSupportExpr place e)
  | .app f a => .app (renameSupportExpr place f) (renameSupportExpr place a)
  | .lam t b => .lam (renameSupportExpr place t) (renameSupportExpr place b)
  | .forallE t b => .forallE (renameSupportExpr place t) (renameSupportExpr place b)
  | .letE t val b => .letE (renameSupportExpr place t) (renameSupportExpr place val)
      (renameSupportExpr place b)
  | .fvar i t => .fvar i (renameSupportExpr place t)
  | e => e

/-- All source declaration data is fixed by the reference version. Placement
renames only constant identities and references, including inductive and rule
metadata. Universe parameter positions and reducibility hints are retained. -/
def renameSupportDecl (place : Name → Name) (ci : ConstantInfo) : ConstantInfo :=
  let cv := ci.toConstantVal
  let cv' := { cv with «name» := place cv.name, type := renameSupportExpr place cv.type }
  match ci with
  | .axiomInfo _ => .axiomInfo cv'
  | .thmInfo _ => .thmInfo cv'
  | .defnInfo _ b h => .defnInfo cv' (renameSupportExpr place b) h
  | .indInfo _ caps => .indInfo cv'
      { caps with etaCtor := place caps.etaCtor, all := caps.all.map place, ctors := caps.ctors.map place }
  | .ctorInfo _ np nf => .ctorInfo cv' np nf
  | .recInfo _ major rulePrefix rules => .recInfo cv' major rulePrefix
      (rules.map fun r => { r with
        ctor := place r.ctor
        rhs := renameSupportExpr place r.rhs
        fire := match r.fire with
          | .plain => .plain
          | .nested us pins => .nested us (pins.map (renameSupportExpr place)) })

@[simp] theorem renameSupportDecl_name (place : Name → Name) (ci : ConstantInfo) :
    (renameSupportDecl place ci).name = place ci.name := by cases ci <;> rfl

@[simp] theorem renameSupportDecl_params (place : Name → Name) (ci : ConstantInfo) :
    (renameSupportDecl place ci).toConstantVal.levelParams = ci.toConstantVal.levelParams := by
  cases ci <;> rfl

/-- A conflicting support identity is never an actual identity after fresh
placement. In particular the model construction cannot silently replace its
input declaration with the pinned declaration at that name. -/
theorem renamed_support_no_clash (actual : Env) (kept : List Name) (ci : ConstantInfo)
    (hn : ci.name ∉ kept) :
    ∀ c ∈ actual.consts,
      (renameSupportDecl (supportPlacement (actual.consts.map ConstantInfo.name) kept) ci).name ≠
        c.name := by
  intro c hc hname
  have hf := supportPlacement_fresh (actual.consts.map ConstantInfo.name) kept hn
  apply hf
  exact List.mem_map.mpr ⟨c, hc, by simpa only [renameSupportDecl_name] using hname.symm⟩

/-- Renaming the projection metadata of a fixed support template, including
its constructor and field type bodies. Universe levels remain bound locally. -/
def renameSupportTable (place : Name → Name) (tbl : ProjTable) : ProjTable :=
  { tbl with
    structName := place tbl.structName
    ctor := place tbl.ctor
    bodies := tbl.bodies.map (renameSupportExpr place) }

/-- A copy of fixed reference data under an injective placement of constant
names. The original template and its declaration order are independent of the
actual input; placement changes only identities and their occurrences. -/
def renameSupportEnv (place : Name → Name) (image : Env) : Env :=
  ⟨image.consts.map (renameSupportDecl place), image.tables.map (renameSupportTable place)⟩

/-- Injective placement commutes with the fixed template's constant lookup,
including absence and duplicate-name lookup order. -/
theorem renameSupportEnv_find (place : Name → Name) (hi : Function.Injective place)
    (image : Env) (n : Name) :
    (renameSupportEnv place image).find? (place n) =
      (image.find? n).map (renameSupportDecl place) := by
  classical
  unfold Env.find? renameSupportEnv
  have hp : ((fun x => x.name == place n) ∘ renameSupportDecl place) =
      (fun x => x.name == n) := by
    funext ci
    simp only [Function.comp_apply, renameSupportDecl_name]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, hi.eq_iff])
  simp only [List.find?_map, hp]

/-- A renamed template exposes precisely the copied source projection table.
The constant-presence gate and first-table lookup order are preserved. -/
theorem renameSupportEnv_findTable (place : Name → Name) (hi : Function.Injective place)
    (image : Env) (n : Name) :
    (renameSupportEnv place image).findTable? (place n) =
      (image.findTable? n).map (renameSupportTable place) := by
  classical
  simp only [Env.findTable?, renameSupportEnv_find place hi, Option.isSome_map]
  split
  · have hp : ((fun x => x.structName == place n) ∘ renameSupportTable place) =
        (fun x => x.structName == n) := by
      funext tbl
      simp only [Function.comp_apply, renameSupportTable]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, hi.eq_iff])
    simp only [renameSupportEnv, List.find?_map, hp]
  · rfl

/-- Every source field position is available in the renamed support table.
This is the projection-lookup premise consumed by exact denotation transport. -/
theorem renameSupportEnv_findProj (place : Name → Name) (hi : Function.Injective place)
    {image : Env} {n i entry} (hf : image.findProj? n i = some entry) :
    ∃ copied, (renameSupportEnv place image).findProj? (place n) i = some copied := by
  unfold Env.findProj? at hf ⊢
  rw [renameSupportEnv_findTable place hi]
  cases ht : image.findTable? n with
  | none => simp only [ht] at hf; cases hf
  | some tbl =>
    simp only [ht, Option.map_some] at hf ⊢
    split at hf
    · rename_i hlt
      exact ⟨_, if_pos hlt⟩
    · cases hf

end Kernel.Proof.Native
