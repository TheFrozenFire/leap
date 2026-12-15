import Layered.Stateful.Inductive

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Layered.Check Layered.Sim
open Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Stateful

/-! ### Rows, names and mentions at the installed block -/

theorem EnvRows.unique {ev : env.Environment} {r₁ r₂ : U32 → Option env.Decl}
    (h₁ : EnvRows ev r₁) (h₂ : EnvRows ev r₂) : r₁ = r₂ :=
  funext fun n => Result.ok_injective ((h₁.map n).symm.trans (h₂.map n))

theorem rowsAfter_some {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl) {n : U32} {d : env.Decl}, rowsAfter rows L n = some d →
      rows n = some d ∨ (d ∈ L ∧ d.«name» = n) := by
  intro L
  induction L generalizing rows with
  | nil => intro n d h; exact .inl h
  | cons x L ih =>
    intro n d h
    rcases ih (rows := Function.update rows x.«name» (some x)) h with h | ⟨hm, hn⟩
    · by_cases hx : n = x.«name»
      · subst hx
        have same : x = d := by simpa using h
        subst same
        exact .inr ⟨List.mem_cons_self, rfl⟩
      · rw [Function.update_of_ne hx] at h
        exact .inl h
    · exact .inr ⟨List.mem_cons_of_mem _ hm, hn⟩

theorem rowsAfter_not_mem {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl) {n : U32}, n ∉ L.map (·.«name») → rowsAfter rows L n = rows n := by
  intro L
  induction L generalizing rows with
  | nil => intro n _; rfl
  | cons x L ih =>
    intro n hn
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    exact (ih (rows := Function.update rows x.«name» (some x)) hn.2).trans
      (Function.update_of_ne hn.1 _ _)

theorem rowsAfter_of_mem {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl), (L.map (·.«name»)).Nodup → ∀ d ∈ L, rowsAfter rows L d.«name» = some d := by
  intro L
  induction L generalizing rows with
  | nil => intro _ d hd; cases hd
  | cons x L ih =>
    intro hnd d hd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (rowsAfter_not_mem (rows := Function.update rows d.«name» (some d)) L hnd.1).trans (by simp)
    · exact ih (rows := Function.update rows x.«name» (some x)) hnd.2 d hd

/-- A name mentioned below a handle in a grown term store is mentioned there in the store the handle
already decodes in. -/
theorem mentionsName_shrink {t t' : term.Terms}
    (hx : ∀ i x, termCell t.scope i = some x → termCell t'.scope i = some x) {e m : U32}
    (hm : MentionsName t' e m) : ∀ {raw : RawTerm}, RawTermDenotes (termCell t.scope) e raw → MentionsName t e m := by
  induction hm with
  | const hcell =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .const ‹_›
  | projOwner hcell =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projOwner ‹_›
  | projArg hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projArg ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamT hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamT ‹_› (ih (by assumption))
  | lamB hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamB ‹_› (ih (by assumption))
  | piT hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piT ‹_› (ih (by assumption))
  | piB hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piB ‹_› (ih (by assumption))
  | letT hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letT ‹_› (ih (by assumption))
  | letV hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letV ‹_› (ih (by assumption))
  | letB hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hx _ _ ‹termCell t.scope _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letB ‹_› (ih (by assumption))

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, r⟩ := forall₂_exists_left rest b h
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

theorem forall₂_exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab rest, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, r⟩ := forall₂_exists_right rest a h
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

theorem zip_mem_of_mem_left {α β : Type} {l₁ : List α} {l₂ : List β} (hlen : l₂.length = l₁.length)
    {a : α} (ha : a ∈ l₁) : ∃ b, (a, b) ∈ l₁.zip l₂ := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hz : j < (l₁.zip l₂).length := by simp; omega
  exact ⟨l₂[j]'(by omega), by simpa [List.getElem_zip] using List.getElem_mem hz⟩

theorem rowsAfter_isSome {rows : U32 → Option env.Decl} :
    ∀ (L : List env.Decl) {n : U32}, (rows n).isSome → (rowsAfter rows L n).isSome := by
  intro L
  induction L generalizing rows with
  | nil => intro n h; exact h
  | cons x L ih =>
    intro n h
    refine ih (rows := Function.update rows x.«name» (some x)) ?_
    by_cases hx : n = x.«name»
    · subst hx; simp
    · rw [Function.update_of_ne hx]; exact h

theorem denotesTerm_raw {s : parse.Input} {e : U32} {tm : Model.Term} (h : DenotesTerm s e tm) :
    ∃ raw, RawTermDenotes (termCell s.t.scope) e raw := by
  induction h with
  | bound c => exact ⟨_, .bound c⟩
  | free c => exact ⟨_, .free c⟩
  | sort c _ => exact ⟨_, .sort c⟩
  | const c _ _ => exact ⟨_, .const c⟩
  | app c _ _ ihf iha =>
    obtain ⟨_, f⟩ := ihf; obtain ⟨_, a⟩ := iha; exact ⟨_, .app c f a⟩
  | lam c _ _ iht ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, b⟩ := ihb; exact ⟨_, .lam c t b⟩
  | pi c _ _ iht ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, b⟩ := ihb; exact ⟨_, .pi c t b⟩
  | letE c _ _ _ iht ihv ihb =>
    obtain ⟨_, t⟩ := iht; obtain ⟨_, v⟩ := ihv; obtain ⟨_, b⟩ := ihb; exact ⟨_, .letE c t v b⟩
  | proj c _ _ iha =>
    obtain ⟨_, a⟩ := iha; exact ⟨_, .proj c a⟩
  | natLit c => exact ⟨_, .natLit c⟩
  | strLit c => exact ⟨_, .strLit c⟩

/-- The handles of a raw row's type and rule right-hand sides. -/
def rowTermHandles (raw : env.Decl) : List U32 :=
  raw.ty :: (match raw.kind with
    | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
    | _ => List.nil)

/-- A model row's type or rule right-hand side is denoted by one of the raw row's handles. -/
theorem row_term_handles {s : parse.Input} {raw : env.Decl} {r : Model.Row} (h : DenotesRow s raw r)
    {e : Model.Term} (he : e ∈ r.type :: (match r.kind with
      | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
      | _ => List.nil)) :
    ∃ eh ∈ rowTermHandles raw, DenotesTerm s eh e := by
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨raw.ty, List.mem_cons_self, h.type⟩
  · have hk := h.kind
    cases hrk : r.kind with
    | recursor np ni nm nmin rules kf ind =>
      rw [hrk] at hk he
      obtain ⟨rl, hrl, rfl⟩ := List.mem_map.mp he
      unfold rowTermHandles
      cases hrr : raw.kind with
      | Recursor np' ni' nm' nmin' rules' kf' ind' =>
        rw [hrr] at hk
        obtain ⟨-, -, -, -, hrules, -, -⟩ := hk
        obtain ⟨rlRaw, hmem, hden⟩ := forall₂_exists_left hrules rl hrl
        exact ⟨rlRaw.rhs, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rlRaw, hmem, rfl⟩), hden.2.2⟩
      | _ => rw [hrr] at hk; simp [DenotesKind] at hk
    | _ => rw [hrk] at he; simp at he

/-- Each handle of a denoted raw row's type and rule right-hand sides denotes a term. -/
theorem row_handles_denote {s : parse.Input} {raw : env.Decl} {r : Model.Row} (h : DenotesRow s raw r)
    {eh : U32} (he : eh ∈ rowTermHandles raw) : ∃ tm, DenotesTerm s eh tm := by
  unfold rowTermHandles at he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, h.type⟩
  · have hk := h.kind
    cases hrr : raw.kind with
    | Recursor np ni nm nmin rules kf ind =>
      rw [hrr] at he hk
      obtain ⟨rlRaw, hmem, rfl⟩ := List.mem_map.mp he
      cases hrk : r.kind with
      | recursor np' ni' nm' nmin' rules' kf' ind' =>
        rw [hrk] at hk
        obtain ⟨-, -, -, -, hrules, -, -⟩ := hk
        obtain ⟨rl, -, hden⟩ := forall₂_exists_right hrules rlRaw hmem
        exact ⟨_, hden.2.2⟩
      | _ => rw [hrk] at hk; simp [DenotesKind] at hk
    | _ => rw [hrr] at he; simp at he

end Layered.Stateful
