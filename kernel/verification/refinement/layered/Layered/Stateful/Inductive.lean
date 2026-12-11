import Layered.Stateful.InductiveZeroRank
import LeapRefinement.Host.Transfer.Exclusive
import Model.Module.Cone
import Layered.Check.InductiveDeclareEntry
import Layered.Check.CheckBlockNested
import Layered.Check.NestedSetSupported
import Layered.Check.InputShape
import Layered.Check.GenerationVerdicts
import Layered.Stateful.CheckerFrames

/-!
# Milestone 3 inductive block decomposition (`inductive.rs`, `stateful-layer-m3-inductive.md`)

Complete stage-by-stage statement decomposition of `inductive.add_typed` (`Declare.lean`) against
`fd7185ea7f`, matching `stateful-layer-m3-inductive.md` §§1.3–2.9 (`BlockRecords.Generated` only;
Row N4 `check_zero_rank` / `check_zero_rank_inner` lives in `Layered.Stateful.InductiveZeroRank`):
- §1.3: `identical_inductive_sim` (`declaration/identical.rs`);
- §1.4: `finish_package_frame`, `stage_store_spec`, `take_package_store_frame`,
  `take_package_store_spec`, `return_package_verdicts_frame`, `return_package_verdicts_rep`;
- §1.5 (body-level `save_decls` chain, `host-interface.md:225`): `DeclMapReply`, `saveDeclsReply`,
  `save_decls_reply_spec` (exercising both `Arc::get_mut` branches under `ArcReplyOK` with explicit
  empty-holders precondition), pure source `restore_decls_ok` / `discard_decls_err`, dual-path
  `SavedDeclsMode`/`EnvJournaledDuringSave`/`OuterMarksUntouched`/`RepPhysFailedDuringSave`/
  `IndFailCoreDuringSave`, `with_saved_decls_reply_err`, and monomorphized
  `with_saved_decls_gen_aux_reply_frame`;
- §2.2 S0–S5: front checks, formers (`type_former_telescope`, `check_type_formers`,
  `check_ctor_param_domains`), `declare_checked_inductives`, constructors (`unannotated`,
  `expose_head`, `positive`, `check_ctor`, `check_ctors`), and elimination
  (`eliminates_only_into_prop`);
- §2.2 S6: recursor generation and computation rules (`binder_locals`, `motive_info`,
  `motive_infos`, `ctor_fields`, `minor_premise`, `minor_premises`, `Recursors.rule`/`rules`/
  `declarations`, `recursor_declarations`, `without_rules`, `RecursorApp.check_rule`,
  `recursor_rules_preserve_types`, `check_recursor_rules`, `check_computation_rules`,
  `install_rules`);
- §2.2 N1–N3, N5–N6, S7: nested discovery, group order, auxiliary generation, restoration,
  public constructors, occurrences, restored checks, metadata, validation;
- §2.3: `may_have_nested_sound` (non-hitting characterization below `np` leading `Pi`s);
- §§2.4–2.6: `BlockStageInv`, body-level `save_decls`-chain frames (`generateNestedReply`,
  `checkBlockWithStoreReply`, `checkBlockReply`), and `inductive_unsafe_block_body_sim`;
- §2.9: `ConeReachable` through `add_typed_refs_in_cone` (`RefsInCone`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Transfer
open Layered.Terms Layered.Check Layered.Session Layered.Sim

noncomputable section

namespace Leap.Refinement.Terms

theorem List.mem_flatMap_getElem {α β : Type} {l : List α} {f : α → List β} {a : β}
    {i : Nat} (h : i < l.length) (ha : a ∈ f (l[i]'h)) : a ∈ l.flatMap f :=
  List.mem_flatMap.mpr ⟨l[i]'h, List.getElem_mem _, ha⟩

/-- Constant-name and projection-owner handles occurring in a raw term. -/
def RawTerm.nameHandles : RawTerm → List U32
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => []
  | .const n _ => [n]
  | .proj n _ s => n :: s.nameHandles
  | .app f a => f.nameHandles ++ a.nameHandles
  | .lam d b | .pi d b => d.nameHandles ++ b.nameHandles
  | .letE t v b => t.nameHandles ++ v.nameHandles ++ b.nameHandles

theorem RawTerm.shift_nameHandles (t : RawTerm) (cutoff amount : Nat) :
    (t.shift cutoff amount).nameHandles = t.nameHandles := by
  induction t generalizing cutoff with
  | bound i => simp [RawTerm.shift, RawTerm.nameHandles]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ihf iha => simp [RawTerm.shift, RawTerm.nameHandles, ihf, iha]
  | lam _ _ iht ihb | pi _ _ iht ihb => simp [RawTerm.shift, RawTerm.nameHandles, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp [RawTerm.shift, RawTerm.nameHandles, iht, ihv, ihb]
  | proj _ _ _ ihs => simp [RawTerm.shift, RawTerm.nameHandles, ihs]

theorem RawTerm.substBlock_nameHandles :
    ∀ (t : RawTerm) (args : List RawTerm) (d : Nat),
      ∀ a ∈ (t.substBlock args d).nameHandles,
        a ∈ t.nameHandles ∨ a ∈ args.flatMap RawTerm.nameHandles := by
  intro t
  induction t with
  | bound i =>
    intro args d a ha
    simp only [RawTerm.substBlock] at ha
    split_ifs at ha with h1 h2
    · simp [RawTerm.nameHandles] at ha
    · right
      rw [RawTerm.shift_nameHandles] at ha
      exact List.mem_flatMap_getElem (f := RawTerm.nameHandles) (by omega) ha
    · simp [RawTerm.nameHandles] at ha
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro args d a ha; exact Or.inl ha
  | app f a ihf iha =>
    intro args d x hx
    simp only [RawTerm.substBlock, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · rcases ihf args d x hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases iha args d x hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | lam t b iht ihb =>
    intro args d x hx
    simp only [RawTerm.substBlock, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · rcases iht args d x hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases ihb args (d + 1) x hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | pi t b iht ihb =>
    intro args d x hx
    simp only [RawTerm.substBlock, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · rcases iht args d x hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases ihb args (d + 1) x hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | letE t v b iht ihv ihb =>
    intro args d x hx
    simp only [RawTerm.substBlock, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · rcases iht args d x hx with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr h
    · rcases ihv args d x hx with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    · rcases ihb args (d + 1) x hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | proj n i s ihs =>
    intro args d x hx
    simp only [RawTerm.substBlock, RawTerm.nameHandles, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl (Or.inl rfl)
    · rcases ihs args d x hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- `substOne` introduces no name handle outside `t` and `val`. -/
theorem RawTerm.substOne_nameHandles {t val : RawTerm} :
    ∀ a ∈ (t.substOne val 0).nameHandles, a ∈ t.nameHandles ∨ a ∈ val.nameHandles := by
  intro a ha
  have h := RawTerm.substBlock_nameHandles t ([val] : List RawTerm) 0 a
  simp only [RawTerm.substOne, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  exact h ha

theorem RawTerm.close_nameHandles (v : U32) :
    ∀ (t : RawTerm) (d : Nat), (t.close v d).nameHandles = t.nameHandles := by
  intro t
  induction t with
  | free w =>
    intro d
    by_cases h : w = v <;> simp [RawTerm.close, RawTerm.nameHandles, h]
  | app f a ihf iha => intro d; simp [RawTerm.close, RawTerm.nameHandles, ihf d, iha d]
  | lam t b iht ihb => intro d; simp [RawTerm.close, RawTerm.nameHandles, iht d, ihb (d + 1)]
  | pi t b iht ihb => intro d; simp [RawTerm.close, RawTerm.nameHandles, iht d, ihb (d + 1)]
  | letE t x b iht ihx ihb =>
    intro d; simp [RawTerm.close, RawTerm.nameHandles, iht d, ihx d, ihb (d + 1)]
  | proj n i s ihs => intro d; simp [RawTerm.close, RawTerm.nameHandles, ihs d]
  | _ => intro d; rfl

theorem RawTerm.absRange_nameHandles (lo hi : Nat) :
    ∀ (t : RawTerm) (d : Nat),
      ∀ a ∈ (t.absRange lo hi d).nameHandles, a ∈ t.nameHandles := by
  intro t
  induction t with
  | bound _ | natLit _ | strLit _ | sort _ | const _ _ => intro d a ha; exact ha
  | free w =>
    intro d a ha
    by_cases h : lo ≤ w.val ∧ w.val < hi <;> simp [RawTerm.absRange, RawTerm.nameHandles, h] at ha
  | app f a ihf iha =>
    intro d x hx
    simp only [RawTerm.absRange, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (ihf d x h)
    · exact Or.inr (iha d x h)
  | lam t b iht ihb =>
    intro d x hx
    simp only [RawTerm.absRange, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (iht d x h)
    · exact Or.inr (ihb (d + 1) x h)
  | pi t b iht ihb =>
    intro d x hx
    simp only [RawTerm.absRange, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (iht d x h)
    · exact Or.inr (ihb (d + 1) x h)
  | letE t v b iht ihv ihb =>
    intro d x hx
    simp only [RawTerm.absRange, RawTerm.nameHandles, List.mem_append] at hx ⊢
    rcases hx with (h | h) | h
    · exact Or.inl (Or.inl (iht d x h))
    · exact Or.inl (Or.inr (ihv d x h))
    · exact Or.inr (ihb (d + 1) x h)
  | proj n i s ihs =>
    intro d x hx
    simp only [RawTerm.absRange, RawTerm.nameHandles, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (ihs d x hx)

end Leap.Refinement.Terms

namespace Layered.Check

theorem RawLvlMap.nameHandles {R : U32 → U32 → Prop} {raw raw' : RawTerm}
    (h : RawLvlMap R raw raw') : raw'.nameHandles = raw.nameHandles := by
  induction h with
  | bound => rfl
  | free => rfl
  | sort _ => rfl
  | const _ => rfl
  | app _ _ ihf iha => simp [RawTerm.nameHandles, ihf, iha]
  | lam _ _ iht ihb => simp [RawTerm.nameHandles, iht, ihb]
  | pi _ _ iht ihb => simp [RawTerm.nameHandles, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp [RawTerm.nameHandles, iht, ihv, ihb]
  | proj _ ih => simp [RawTerm.nameHandles, ih]
  | natLit => rfl
  | strLit => rfl

theorem Unannotates.nameHandles {unary binary : List (Option U32)} {raw raw' : RawTerm}
    (h : Unannotates unary binary raw raw') :
    ∀ a ∈ raw'.nameHandles, a ∈ raw.nameHandles := by
  induction h with
  | refl => intro a ha; exact ha
  | unary _ _ ih => intro a ha; exact List.mem_append.mpr (Or.inr (ih a ha))
  | binary _ _ ih =>
    intro a ha
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (ih a ha))))

end Layered.Check

namespace Leap.Refinement.Terms

/-- Each constant name or projection owner of a denoting model term is denoted by one of the
name handles of a raw term that denotes the same handle. -/
theorem RawTermDenotes.mentions_subset {s : parse.Input} :
    ∀ {e : U32} {raw : RawTerm} {tm : Model.Term},
      RawTermDenotes (termCell s.t.scope) e raw → DenotesTerm s e tm →
      ∀ n ∈ tm.mentions, ∃ h ∈ raw.nameHandles, DenotesName s h n := by
  intro e raw tm hr hd
  induction hr generalizing tm with
  | bound hc =>
    cases hd with
    | bound _ => simp [Model.Term.mentions]
    | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | free hc =>
    cases hd with
    | free _ => simp [Model.Term.mentions]
    | bound h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | sort hc =>
    cases hd with
    | sort _ _ => simp [Model.Term.mentions]
    | bound h | free h | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | natLit hc =>
    cases hd with
    | natLit _ => simp [Model.Term.mentions]
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | strLit h =>
      rw [hc] at h; cases h
  | strLit hc =>
    cases hd with
    | strLit _ => simp [Model.Term.mentions]
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h =>
      rw [hc] at h; cases h
  | const hc =>
    cases hd with
    | const h hn _ =>
      rw [hc] at h; cases h
      intro n hn'
      simp only [Model.Term.mentions, List.mem_singleton] at hn'
      subst hn'
      exact ⟨_, by simp [RawTerm.nameHandles], hn⟩
    | bound h | free h | sort h _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | app hc hrf hra ihf iha =>
    cases hd with
    | app h hf ha =>
      rw [hc] at h; cases h
      intro n hn
      simp only [Model.Term.mentions, List.mem_append] at hn
      rcases hn with hn | hn
      · obtain ⟨x, hx, hxn⟩ := ihf hf n hn
        exact ⟨x, List.mem_append.mpr (Or.inl hx), hxn⟩
      · obtain ⟨x, hx, hxn⟩ := iha ha n hn
        exact ⟨x, List.mem_append.mpr (Or.inr hx), hxn⟩
    | bound h | free h | sort h _ | const h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | lam hc hrt hrb iht ihb =>
    cases hd with
    | lam h ht hb =>
      rw [hc] at h; cases h
      intro n hn
      simp only [Model.Term.mentions, List.mem_append] at hn
      rcases hn with hn | hn
      · obtain ⟨x, hx, hxn⟩ := iht ht n hn
        exact ⟨x, List.mem_append.mpr (Or.inl hx), hxn⟩
      · obtain ⟨x, hx, hxn⟩ := ihb hb n hn
        exact ⟨x, List.mem_append.mpr (Or.inr hx), hxn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | pi hc hrt hrb iht ihb =>
    cases hd with
    | pi h ht hb =>
      rw [hc] at h; cases h
      intro n hn
      simp only [Model.Term.mentions, List.mem_append] at hn
      rcases hn with hn | hn
      · obtain ⟨x, hx, hxn⟩ := iht ht n hn
        exact ⟨x, List.mem_append.mpr (Or.inl hx), hxn⟩
      · obtain ⟨x, hx, hxn⟩ := ihb hb n hn
        exact ⟨x, List.mem_append.mpr (Or.inr hx), hxn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | letE hc hrt hrv hrb iht ihv ihb =>
    cases hd with
    | letE h ht hv hb =>
      rw [hc] at h; cases h
      intro n hn
      simp only [Model.Term.mentions, List.mem_append] at hn
      rcases hn with (hn | hn) | hn
      · obtain ⟨x, hx, hxn⟩ := iht ht n hn
        exact ⟨x, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))), hxn⟩
      · obtain ⟨x, hx, hxn⟩ := ihv hv n hn
        exact ⟨x, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx))), hxn⟩
      · obtain ⟨x, hx, hxn⟩ := ihb hb n hn
        exact ⟨x, List.mem_append.mpr (Or.inr hx), hxn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | proj hc hrs ih =>
    cases hd with
    | proj h hn ha =>
      rw [hc] at h; cases h
      intro n hmem
      simp only [Model.Term.mentions, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact ⟨_, List.mem_cons_self, hn⟩
      · obtain ⟨x, hx, hxn⟩ := ih ha n hmem
        exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h


/-- Each name handle of a raw term denotes a constant name or projection owner mentioned by any
model term denoting the same handle. -/
theorem RawTermDenotes.nameHandles_mem {s : parse.Input} :
    ∀ {e : U32} {raw : RawTerm} {tm : Model.Term},
      RawTermDenotes (termCell s.t.scope) e raw → DenotesTerm s e tm →
      ∀ h ∈ raw.nameHandles, ∃ n ∈ tm.mentions, DenotesName s h n := by
  intro e raw tm hr hd
  induction hr generalizing tm with
  | bound hc =>
    cases hd with
    | bound _ => simp [RawTerm.nameHandles]
    | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | free hc =>
    cases hd with
    | free _ => simp [RawTerm.nameHandles]
    | bound h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | sort hc =>
    cases hd with
    | sort _ _ => simp [RawTerm.nameHandles]
    | bound h | free h | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | natLit hc =>
    cases hd with
    | natLit _ => simp [RawTerm.nameHandles]
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | strLit h =>
      rw [hc] at h; cases h
  | strLit hc =>
    cases hd with
    | strLit _ => simp [RawTerm.nameHandles]
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h =>
      rw [hc] at h; cases h
  | const hc =>
    cases hd with
    | const h hn _ =>
      rw [hc] at h; cases h
      intro x hx
      simp only [RawTerm.nameHandles, List.mem_singleton] at hx
      subst hx
      exact ⟨_, by simp [Model.Term.mentions], hn⟩
    | bound h | free h | sort h _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | app hc hrf hra ihf iha =>
    cases hd with
    | app h hf ha =>
      rw [hc] at h; cases h
      intro x hx
      simp only [RawTerm.nameHandles, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨n, hn, hdn⟩ := ihf hf x hx
        exact ⟨n, List.mem_append.mpr (Or.inl hn), hdn⟩
      · obtain ⟨n, hn, hdn⟩ := iha ha x hx
        exact ⟨n, List.mem_append.mpr (Or.inr hn), hdn⟩
    | bound h | free h | sort h _ | const h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | lam hc hrt hrb iht ihb =>
    cases hd with
    | lam h ht hb =>
      rw [hc] at h; cases h
      intro x hx
      simp only [RawTerm.nameHandles, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨n, hn, hdn⟩ := iht ht x hx
        exact ⟨n, List.mem_append.mpr (Or.inl hn), hdn⟩
      · obtain ⟨n, hn, hdn⟩ := ihb hb x hx
        exact ⟨n, List.mem_append.mpr (Or.inr hn), hdn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | pi hc hrt hrb iht ihb =>
    cases hd with
    | pi h ht hb =>
      rw [hc] at h; cases h
      intro x hx
      simp only [RawTerm.nameHandles, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨n, hn, hdn⟩ := iht ht x hx
        exact ⟨n, List.mem_append.mpr (Or.inl hn), hdn⟩
      · obtain ⟨n, hn, hdn⟩ := ihb hb x hx
        exact ⟨n, List.mem_append.mpr (Or.inr hn), hdn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | letE hc hrt hrv hrb iht ihv ihb =>
    cases hd with
    | letE h ht hv hb =>
      rw [hc] at h; cases h
      intro x hx
      simp only [RawTerm.nameHandles, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨n, hn, hdn⟩ := iht ht x hx
        exact ⟨n, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hn))), hdn⟩
      · obtain ⟨n, hn, hdn⟩ := ihv hv x hx
        exact ⟨n, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hn))), hdn⟩
      · obtain ⟨n, hn, hdn⟩ := ihb hb x hx
        exact ⟨n, List.mem_append.mpr (Or.inr hn), hdn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | proj h _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h
  | proj hc hrs ih =>
    cases hd with
    | proj h hn ha =>
      rw [hc] at h; cases h
      intro x hx
      simp only [RawTerm.nameHandles, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, by simp [Model.Term.mentions], hn⟩
      · obtain ⟨n, hn', hdn⟩ := ih ha x hx
        exact ⟨n, by simp only [Model.Term.mentions, List.mem_cons]; exact Or.inr hn', hdn⟩
    | bound h | free h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | natLit h | strLit h =>
      rw [hc] at h; cases h

/-- Every `DenotesTerm` handle decodes to a raw term. -/
theorem DenotesTerm.exists_raw {s : parse.Input} :
    ∀ {e : U32} {tm : Model.Term}, DenotesTerm s e tm →
      ∃ raw, RawTermDenotes (termCell s.t.scope) e raw := by
  intro e tm hd
  induction hd with
  | bound h => exact ⟨_, .bound h⟩
  | free h => exact ⟨_, .free h⟩
  | sort h _ => exact ⟨_, .sort h⟩
  | const h _ _ => exact ⟨_, .const h⟩
  | app h _ _ ihf iha =>
    obtain ⟨rf, hrf⟩ := ihf
    obtain ⟨ra, hra⟩ := iha
    exact ⟨_, .app h hrf hra⟩
  | lam h _ _ iht ihb =>
    obtain ⟨rt, hrt⟩ := iht
    obtain ⟨rb, hrb⟩ := ihb
    exact ⟨_, .lam h hrt hrb⟩
  | pi h _ _ iht ihb =>
    obtain ⟨rt, hrt⟩ := iht
    obtain ⟨rb, hrb⟩ := ihb
    exact ⟨_, .pi h hrt hrb⟩
  | letE h _ _ _ iht ihv ihb =>
    obtain ⟨rt, hrt⟩ := iht
    obtain ⟨rv, hrv⟩ := ihv
    obtain ⟨rb, hrb⟩ := ihb
    exact ⟨_, .letE h hrt hrv hrb⟩
  | proj h _ _ ih =>
    obtain ⟨rs, hrs⟩ := ih
    exact ⟨_, .proj h hrs⟩
  | natLit h => exact ⟨_, .natLit h⟩
  | strLit h => exact ⟨_, .strLit h⟩

end Leap.Refinement.Terms

namespace Layered.Stateful

/-! ### Shared input/freshness well-formedness helpers -/

/-- Name handle `nm` does not denote any already-accepted row in `Model.allRows k.entries`,
so inserting/replacing `nm` preserves `RepRowsForward`. -/
def FreshOfAccepted (k : Model.K) (s : parse.Input) (nm : U32) : Prop :=
  ∀ r ∈ Model.allRows k.entries, ¬ DenotesName s nm r.name

/-- Expression handles of an `inductive.Info` (`motive`, `major`, `indices`) lie in `t.scope`. -/
structure InfoHandlesIn (t : term.Terms) (info : inductive.Info) : Prop where
  indices : ∀ i ∈ info.indices.val, i.val < termLen t.scope
  major : info.major.val < termLen t.scope
  motive : info.motive.val < termLen t.scope

/-- Handle and name well-formedness of an `inductive.Recursors` bundle against `(t, nLen)`. -/
structure RecursorsWF (t : term.Terms) (nLen : Nat) (recs : inductive.Recursors) : Prop where
  names : ∀ n ∈ recs.names.val, n.val < nLen
  universes : ∀ u ∈ recs.universes.val, u.val < nLen
  levels : ∀ l ∈ recs.levels.val, l.val < arenaLen t.u.levels
  params : ∀ p ∈ recs.params.val, p.val < termLen t.scope
  motives : ∀ m ∈ recs.motives.val, m.val < termLen t.scope
  minors : ∀ m ∈ recs.minors.val, m.val < termLen t.scope

/-- Handle and name well-formedness of an `inductive.RecursorApp` against `(t, nLen)`. -/
structure RecursorAppWF (t : term.Terms) (nLen : Nat) (app : inductive.RecursorApp) : Prop where
  «name» : app.«name».val < nLen
  induct : app.induct.val < nLen
  levels : ∀ l ∈ app.levels.val, l.val < arenaLen t.u.levels
  inductLevels : ∀ l ∈ app.induct_levels.val, l.val < arenaLen t.u.levels
  pref : ∀ p ∈ app.«prefix».val, p.val < termLen t.scope
  inductArgs : ∀ a ∈ app.induct_args.val, a.val < termLen t.scope

/-- Handle and name well-formedness of block inputs `(inds, ctors)` against `s`. -/
def BlockInputsWF (s : parse.Input) (inds : List inductive.Ind) (ctors : List inductive.Ctor) :
    Prop :=
  (∀ ind ∈ inds, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind) ∧
  (∀ c ∈ ctors, CtorHandlesIn s.t c ∧ CtorNamesIn (arenaLen s.env.names) c)

/-- Handle and name well-formedness of `inductive.BlockHeader` against `s`. -/
def BlockHeaderWF (s : parse.Input) (hdr : inductive.BlockHeader) : Prop :=
  (∀ n ∈ hdr.names.val, n.val < arenaLen s.env.names) ∧
  (∀ p ∈ hdr.ps.val, p.val < arenaLen s.env.names) ∧
  (∀ l ∈ hdr.levels.val, l.val < arenaLen s.t.u.levels)

/-- `ordered_ctors`: the constructors are grouped by family in the order of the formers, each family's in its own
order. -/
def CtorsFamilyMajor (inds : List inductive.Ind) (ctors : List inductive.Ctor) : Prop :=
  ctors = inds.flatMap fun i => ctors.filter (·.induct == i.d.«name»)

/-- Denotation tie between lowered `(inds, ctors, header)` block inputs and `b : Model.BlockDecl`. -/
def DenotesBlockInputs (s : parse.Input) (inds : List inductive.Ind)
    (ctors : List inductive.Ctor) (hdr : inductive.BlockHeader) (b : Model.BlockDecl) : Prop :=
  inds ≠ [] ∧
  hdr.np.val = b.params ∧
  hdr.names.val = inds.map (·.d.«name») ∧
  hdr.ps.val.Nodup ∧
  (∀ i₀ rest, inds = i₀ :: rest → hdr.ps.val = i₀.d.params.val) ∧
  List.Forall₂ (fun p l => arenaCell s.t.u.levels l.val = some (.Param p)) hdr.ps.val hdr.levels.val ∧
  (∀ c ∈ ctors, c.induct ∈ hdr.names.val) ∧
  ctors.length = (inds.map (·.ctors.val.length)).sum ∧
  List.Forall₂ (fun (ind : inductive.Ind) (t : Model.IndDecl) =>
    DenotesSig s ind.d t.sig ∧
    ind.d.params.val.Nodup ∧
    ind.d.«partial» = false ∧
    ind.all.val = hdr.names.val ∧
    ind.ctors.val = (ctors.filter (fun c => c.induct == ind.d.«name»)).map (·.d.«name») ∧
    ind.params.val = b.params ∧ ind.indices.val = t.indices ∧ ind.d.unsafe_ = t.unsafeFlag ∧
    List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
      DenotesSig s p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
      p.1.induct = ind.d.«name» ∧ p.1.index.val = p.2 ∧
      p.1.params.val = b.params ∧ p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
      ((ctors.filter (fun c => c.induct == ind.d.«name»)).zipIdx) t.ctors)
    inds b.types

/-! ### §1.3 Identical inductive redeclaration (`declaration/identical.rs`) -/

/-- `identical_redeclaration` on `Declaration.Inductive` is read-only and sound for
`Model.Identical`, using `RepRows.declIdentity` (`DeclIdentityOK`) and `Equal` DAG soundness. -/
theorem identical_inductive_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hcall : declaration.identical.Input.identical_redeclaration s (.Inductive block) = .ok r) :
    r = .Ok true → Model.Identical k.entries (.inductive b.params b.types) := by
  sorry

/-! ### §1.4 Package store and verdict lifecycle -/

/-- Term-side physical well-formedness of an unpacked input (`TermsPhysOK`, `TermNamesIn`,
`freshBase`, zero term leases, and unpacked term arenas, universe map, and hint bases). Shared between `RepPhysFailed`
and `RepPhysFailedDuringSave` so `env`-preserving helpers (`native.record` rewind, nested
container-level checks, and nested recursor restoration) work identically inside and outside
`with_saved_decls` (including the shared-`Arc` save branch where `Unleased` is false). -/
structure TermsOnlyPhys (s : parse.Input) : Prop where
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  termsUnleased :
    s.t.scope.packed.leases = 0#usize ∧
    s.t.scope.extra.leases = 0#usize ∧
    s.t.scope.level_args.leases = 0#usize ∧
    s.t.scope.wide_masks.leases = 0#usize ∧
    s.t.scope.nats.leases = 0#usize ∧
    s.t.scope.strs.leases = 0#usize ∧
    s.t.scope.free_bounds.leases = 0#usize ∧
    s.t.scope.hints.heads.leases = 0#usize ∧
    s.t.scope.hints.previous.leases = 0#usize ∧
    s.t.u.levels.leases = 0#usize ∧
    s.t.u.map.leases = 0#usize
  termsUnpacked :
    s.t.scope.packed.base.flat = none ∧
    s.t.scope.extra.base.flat = none ∧
    s.t.scope.level_args.base.flat = none ∧
    s.t.scope.wide_masks.base.flat = none ∧
    s.t.scope.nats.base.flat = none ∧
    s.t.scope.strs.base.flat = none ∧
    s.t.scope.free_bounds.base.flat = none ∧
    s.t.u.levels.base.flat = none ∧
    s.t.u.map.base.flat = none
  hintBasesUnpacked : HintBasesUnpacked s.t.scope.hints

theorem RepPhysFailed.termsOnly {s : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) : TermsOnlyPhys s where
  terms := h.terms
  termNames := h.termNames
  freshBase := h.freshBase
  termsUnleased := ⟨h.unleased.2.2.2.2.1, h.unleased.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  termsUnpacked := ⟨h.unpacked.1, h.unpacked.2.1, h.unpacked.2.2.1, h.unpacked.2.2.2.1,
    h.unpacked.2.2.2.2.1, h.unpacked.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.1,
    h.unpacked.2.2.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.2.2.1⟩
  hintBasesUnpacked := h.hintBasesUnpacked

/-- `parse.Input.stage_store` (`stateful-layer-m3-inductive.md` §1.4): preserves `StorePhysOK`
and `HolderOK` across every intra-block checker stage, resetting values/verdicts whenever
`context.known()` changes and merging `base_verdicts` when `known` matches. -/
theorem stage_store_spec {s : parse.Input} {st st' stRem : nbe.Store} {ctx : synthetic.Context}
    (hphys : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hbase : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2)
    (hcall : parse.Input.stage_store s st ctx = .ok (st', stRem)) :
    StorePhysOK st' s.t.scope s.env.names ∧
    HolderOK s.t s.env st'.verdict_known st'.native ∧
    st'.verdict_known = ctx.known := by
  obtain ⟨hkey, hfrom⟩ := stage_store_from hcall
  obtain ⟨selected, -, hsel, hstore⟩ := stage_store_fields hcall
  refine ⟨?_, ?_, hkey⟩
  · have hs := storePhysOK_for_context hphys hsel
    rw [hstore]
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h3⟩⟩ := hs
    exact ⟨⟨h1, h1'⟩, ⟨h2, h3⟩⟩
  · intro c hc m hm
    rcases hfrom m hm with ⟨hm', hk⟩ | ⟨hb, hk⟩
    · exact hhold c (hk ▸ hc) m hm'
    · exact hbase c (hk ▸ hc) m hb

/-- Physical rewind lemma for `native.record` (`native.rs:28-50`), usable from `IndFailCore`
without `EnvOK` or `HolderOK`: `native.record` checkpoints and rewinds `s.t` around every
operation, preserving `TermsOnlyPhys` and bidirectional `ArenasExtend`. -/
theorem native_record_phys_rewind {s : parse.Input} {t' : term.Terms} {ctx : synthetic.Context}
    {verdicts verdicts' : std.collections.hash.map.HashMap U32 Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ops : Slice U32}
    (ht : TermsOnlyPhys s)
    (hcall : native.record s.t s.env ctx verdicts ops = .ok (t', verdicts')) :
    ArenasExtend s { s with t := t' } ∧
    ArenasExtend { s with t := t' } s ∧
    TermsOnlyPhys { s with t := t' } := by
  sorry

/-- `parse.Input.take_package_store` full `Rep` spec (`stateful-layer-m3-inductive.md` §1.4):
establishes `StorePhysOK` and `HolderOK` on `checks` while preserving `Rep` apart from temporarily
moving out `package_verdicts`. -/
theorem take_package_store_spec {s s' : parse.Input} {checks : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.take_package_store s = .ok (checks, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ s'.env = s.env ∧
    StorePhysOK checks s'.t.scope s'.env.names ∧
    HolderOK s'.t s'.env checks.verdict_known checks.native ∧
    Rep { s' with package_verdicts := s.package_verdicts } k g ctr := by
  sorry

/-! ### Replacing `package_verdicts`

The failed-input core and its parts read no field but the projections of `t`, `env`, `dependencies`
and the arenas, so replacing `package_verdicts` keeps them. -/

/-- `ArenasExtend` between two inputs that differ only in `package_verdicts`. -/
theorem arenasExtend_of_packageVerdicts {s : parse.Input} {pv} :
    ArenasExtend s { s with package_verdicts := pv } :=
  ⟨Layered.Check.TermsPrefix.refl _, NamesPrefix.refl _, TermArenasExtend.refl _, ArenaExtends.refl _,
   ArenaExtends.refl _, ArenaExtends.refl _⟩
theorem RepPhysFailed.of_packageVerdicts {s : parse.Input} {rows : U32 → Option env.Decl} {pv}
    (h : RepPhysFailed s rows) : RepPhysFailed { s with package_verdicts := pv } rows :=
  ⟨h.envRows, h.keys, h.terms, h.termNames, h.envNames, h.envHandles, h.quotValid, h.unpacked,
   h.freshBase, h.compactNone, h.unleased, h.depsTail, h.hintBasesUnpacked⟩

theorem RepRowsForward.of_packageVerdicts {s : parse.Input} {k : Model.K} {g : RepGhost} {pv}
    (h : RepRowsForward s k g) : RepRowsForward { s with package_verdicts := pv } k g := by
  intro r hr
  obtain ⟨i, raw, h1, h2⟩ := h r hr
  exact ⟨i, raw, h1,
    DenotesRow.mono (arenasExtend_of_packageVerdicts (s := s) (pv := pv)) h2⟩

theorem RepMarks.of_packageVerdicts {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {pv}
    (h : RepMarks s k g ctr) : RepMarks { s with package_verdicts := pv } k g ctr :=
  ⟨h.mark, h.views.congr rfl rfl, h.readers, h.transaction, h.parents, h.owners, h.journaled, h.chain,
   h.nameChain, h.depUndo, h.outermost, h.depUndoDesc, h.outermostUndo, h.constant, h.model⟩

theorem RepCachesFailed.of_packageVerdicts {s : parse.Input} {pv}
    (h : RepCachesFailed s) : RepCachesFailed { s with package_verdicts := pv } :=
  ⟨h.baseHolder, h.constant⟩

theorem IndFailCore.of_packageVerdicts {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {pv}
    (h : IndFailCore s₀ k g ctr s) : IndFailCore s₀ k g ctr { s with package_verdicts := pv } := by
  obtain ⟨htf, hae, rows', hp, hrw, hrm, hrc⟩ := h
  exact ⟨htf, hae, rows', RepPhysFailed.of_packageVerdicts hp, RepRowsForward.of_packageVerdicts hrw,
    RepMarks.of_packageVerdicts hrm, RepCachesFailed.of_packageVerdicts hrc⟩

/-- m3-inductive §1.6: a represented input reached by arena growth from `s₀` satisfies the failed core relative
to `s₀`. -/
theorem IndFailCore.of_rep_extend {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hext : ArenasExtend s₀ s) (hrep : Rep s k g ctr) : IndFailCore s₀ k g ctr s := by
  obtain ⟨unfailed, _, phys, rows, marks, caches, _⟩ := hrep
  refine ⟨unfailed, hext, g.rows, phys.core, rows.complete, ?_, ?_⟩
  · cases g
    exact marks
  · exact ⟨caches.baseHolder, caches.constant⟩

/-- `parse.Input.take_package_store` physical/error frame: moves `s.package_verdicts` into a
fresh `nbe.Store` staged for the current context and runs `native::record` (via
`native_record_phys_rewind`, which rewinds `s.t`), preserving `ArenasExtend` bidirectionally,
`s'.env = s.env`, `IndFailCore`, and `StorePhysOK`. -/
theorem take_package_store_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.take_package_store s = .ok (checks, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ s'.env = s.env ∧
    IndFailCore s₀ k g ctr s' ∧
    StorePhysOK checks s'.t.scope s'.env.names := by
  obtain ⟨ctx, empty, original, staged, _, ops, _, _, horiginal, hstage, _, hrecord,
    hchecks, hout⟩ := Layered.Check.take_package_store_fields hcall
  obtain ⟨unfailed, hbase, rows, phys, forward, marks, caches⟩ := hcore
  obtain ⟨hgrow, hrewind, hterms⟩ := native_record_phys_rewind phys.termsOnly hrecord
  let t' := s'.t
  have heq : s' = { s with t := t', package_verdicts := (nbe.Known.NONE, empty) } := hout
  rw [heq]
  have hunpacked : InputUnpacked { s with t := t' } := by
    obtain ⟨p, e, a, w, n, str, f, l, m⟩ := hterms.termsUnpacked
    exact ⟨p, e, a, w, n, str, f, l, m, phys.unpacked.2.2.2.2.2.2.2.2.2⟩
  have hunleased : Unleased { s with t := t' } := by
    obtain ⟨p, e, a, w, n, str, f, h, hpr, l, m⟩ := hterms.termsUnleased
    exact ⟨phys.unleased.1, phys.unleased.2.1, phys.unleased.2.2.1,
      phys.unleased.2.2.2.1, p, e, a, w, n, str, f, h, hpr, l, m,
      phys.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have phys' : RepPhysFailed { s with t := t' } rows :=
    ⟨phys.envRows, phys.keys, hterms.terms, hterms.termNames, phys.envNames,
      envHandlesIn_mono_terms phys.terms.store.terms.store hterms.terms.store.terms.store
        phys.terms.levels.mem hterms.terms.levels.mem phys.envHandles hgrow.1,
      phys.quotValid, hunpacked, hterms.freshBase, phys.compactNone, hunleased, phys.depsTail,
      hterms.hintBasesUnpacked⟩
  have chain : ((g.marks.reverse.map (·.inpC.t)) ++ [t']).Pairwise TermsPrefix := by
    have old := marks.chain
    rw [List.pairwise_append] at old ⊢
    refine ⟨old.1, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    exact (old.2.2 x hx s.t (List.mem_singleton_self _)).trans hgrow.1
  have core' : IndFailCore s₀ k g ctr { s with t := t' } := by
    refine ⟨unfailed, Layered.Sim.ArenasExtend.trans hbase hgrow, rows, phys', ?_, ?_, ?_⟩
    · intro row mem
      obtain ⟨nm, raw, present, denotes⟩ := forward row mem
      exact ⟨nm, raw, present, denotes.mono hgrow⟩
    · exact { marks with views := marks.views.congr rfl rfl, chain := chain }
    · exact ⟨caches.baseHolder.grow hgrow.2.2.1 hgrow.2.2.2.1
        (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _), caches.constant⟩
  refine ⟨hgrow, hrewind, rfl, IndFailCore.of_packageVerdicts core', ?_⟩
  obtain ⟨selected, _, hselected, hstaged⟩ := stage_store_fields hstage
  have hpos : StorePhysOK selected s.t.scope s.env.names :=
    storePhysOK_for_context (storePhysOK_with_verdicts horiginal) hselected
  have hstagedPhys : StorePhysOK staged s.t.scope s.env.names := by
    rw [hstaged]
    exact ⟨hpos.termsIn, ⟨hpos.names.lvlNames, hpos.names.valNames⟩⟩
  have hchecksPhys : StorePhysOK checks s.t.scope s.env.names := by
    rw [hchecks]
    exact ⟨hstagedPhys.termsIn, ⟨hstagedPhys.names.lvlNames, hstagedPhys.names.valNames⟩⟩
  exact storePhysOK_mono phys.terms.store.terms.store hterms.terms.store.terms.store
    phys.keys.tables.1 phys.keys.tables.1 hchecksPhys hgrow.1 hgrow.2.1

/-- `parse.Input.return_package_verdicts` physical/error frame: writes `checks.into_verdicts()`
back into `s'.package_verdicts`, preserving `s.t`, `s.env`, and `IndFailCore`. -/
theorem return_package_verdicts_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    s' = { s with package_verdicts := (checks.verdict_known, checks.native) } ∧
    IndFailCore s₀ k g ctr s' := by
  unfold parse.Input.return_package_verdicts at hcall
  obtain ⟨p, hp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold nbe.Store.into_verdicts at hp
  cases Result.ok_injective hp
  cases Result.ok_injective hcall
  exact ⟨rfl, IndFailCore.of_packageVerdicts hcore⟩

/-- `parse.Input.return_package_verdicts` full `Rep` restoration from `HolderOK` on `checks`. -/
theorem return_package_verdicts_rep {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {oldVerdicts}
    (hrep : Rep { s with package_verdicts := oldVerdicts } k g ctr)
    (hhold : HolderOK s.t s.env checks.verdict_known checks.native)
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    Rep s' k g ctr := by
  unfold parse.Input.return_package_verdicts at hcall
  obtain ⟨p, hp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold nbe.Store.into_verdicts at hp
  cases Result.ok_injective hp
  cases Result.ok_injective hcall
  obtain ⟨unfailed, modelUnfailed, phys, rows, marks, caches, jobs⟩ := hrep
  have hext := arenasExtend_of_packageVerdicts
    (s := { s with package_verdicts := oldVerdicts }) (pv := (checks.verdict_known, checks.native))
  refine ⟨unfailed, modelUnfailed, ?_, rows.of_arenasExtend hext rows.envRows,
    RepMarks.of_packageVerdicts (s := { s with package_verdicts := oldVerdicts }) marks, ?_, ?_⟩
  · exact ⟨RepPhysFailed.of_packageVerdicts (s := { s with package_verdicts := oldVerdicts }) phys.core,
      phys.partialShape, phys.live⟩
  · refine ⟨caches.cached, hhold, caches.baseHolder, ?_, caches.poolPhys, caches.entry,
      ⟨caches.literals.cached, caches.literals.memo⟩, caches.declsClosed, ?_, caches.constant⟩
    swap
    · exact caches.fingerprints.mono
        ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    intro st hst
    rcases caches.pool st hst with good | ⟨tag, gen, live, le, holder, bounds, eligible⟩
    · exact .inl good
    · refine .inr ⟨tag, gen, live, le, holder, bounds, ?_⟩
      intro reader ctx hreader htag
      apply eligible reader ctx _ htag
      cases hreader with
      | captured => exact .captured
      | queued hj => exact .queued hj
  · reframe jobs using [@DenotesRow.mono, @DenotesTerm.mono, @DenotesName.mono] with [hext]

/-! ### §1.5 Body-level `save_decls` chain (`host-interface.md:225`, `env.rs:869-911`)

Parameterizing `save_decls` by a reply oracle `reply : env.Environment → DeclMapReply` obeying
`ArcReplyOK` exercises both the exclusive undo path (`reply.1 = some _`) and the shared-`Arc`
fallback (`reply.1 = none`), whereas the source function only reaches the exclusive branch under
`FunsExternal.lean:343-345`'s proof device (`ok (some a, fun o => o.getD a)`).

A single `reply` function of the environment is faithful to the real run because the entire
`check_block` chain calls `with_saved_decls` (and hence `save_decls`) at most once per call
(`inductive.rs:3783`, on the nested branch only). Each `…Reply` unfolding below is pinned to the
extracted `Kernel.Funs` source at `deviceReply` (catching any transcription drift immediately).
Over the derived host cores for this chain (`Host/Generated/Bodies`), a bridge lemma
showing that each derived core under `CursorContractsOK` agrees with its `…Reply` unfolding at the
cursor's `.exclusive` reply connects these frames directly to the kernel's run. -/

/-- Reply type of the `.exclusive` `Arc::get_mut` site in `env.Environment.save_decls`
(`env.rs:870`, `Funs.lean:74346`). -/
abbrev DeclMapReply :=
  Option (storage.Map U32 (alloc.sync.Arc env.Decl)) ×
    (Option (storage.Map U32 (alloc.sync.Arc env.Decl)) →
      alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))

/-- Proof-device reply of `FunsExternal.lean:343-345` (`alloc.sync.Arc.get_mut` is defined
unconditionally as `ok (some a, fun o => o.getD a)`): pins every `*Reply` definition to
`Kernel.Funs` with zero hypothesis about `std`. -/
def deviceReply (ev : env.Environment) : DeclMapReply :=
  (some ev.decls, fun o => o.getD ev.decls)

theorem deviceReply_arcReplyOK (ev : env.Environment) : ArcReplyOK ev.decls (deviceReply ev) :=
  ⟨fun _ hx => ⟨(Option.some.inj hx).symm, fun _ => rfl⟩, fun h => nomatch h⟩

/-- Body-level step of `env.Environment.save_decls` (`Funs.lean:74344-74361`) at an arbitrary
`Arc::get_mut` reply. -/
def saveDeclsReply (ev : env.Environment) (reply : DeclMapReply) :
    Result (env.SavedDecls × env.Environment) := do
  let (o, get_mut_back) := reply
  match o with
  | none =>
    let (label, ml) ← env.MapLedger.hold ev.decls_ledger
    let a := get_mut_back none
    let a1 ← lift (alloc.sync.Arc.clone a)
    Result.ok ({ map := some a1, label }, { ev with decls := a, decls_ledger := ml })
  | some decls =>
    let decls1 ←
      storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash decls
    let i ← lift (Std.Usize.wrapping_add ev.saved_decls_undo 1#usize)
    let a := get_mut_back (some decls1)
    Result.ok ({ map := none, label := ev.decls_ledger.label },
      { ev with decls := a, saved_decls_undo := i })

/-- Extraction pin: `env.Environment.save_decls` factors through `saveDeclsReply` at its
`Arc.get_mut` bind (`Funs.lean:74344-74361`). -/
theorem save_decls_eq_bind_reply (ev : env.Environment) :
    env.Environment.save_decls ev =
      (alloc.sync.Arc.get_mut alloc.alloc.Global ev.decls) >>= saveDeclsReply ev := by
  sorry

/-- Dual-path save mode established by `saveDeclsReply` (`env.rs:869-878`) from an entry state
with `s.env.decls_ledger.holders.val = []`:
either the exclusive undo path (`saved.map = none`, `saved_decls_undo` incremented, no ledger
holders) or the shared-`Arc` fallback (`saved.map = some s.env.decls`, `saved_decls_undo`
unchanged, one `decls_ledger` holder at `saved.label`). -/
def SavedDeclsMode (s : parse.Input) (saved : env.SavedDecls) (ev : env.Environment) : Prop :=
  saved.label = s.env.decls_ledger.label ∧
  match saved.map with
  | none =>
      ev.saved_decls_undo.val = s.env.saved_decls_undo.val + 1 ∧
      ev.decls_ledger.holders.val = []
  | some map =>
      ev.saved_decls_undo = s.env.saved_decls_undo ∧
      map = s.env.decls ∧
      ev.decls_ledger.holders.val = [(saved.label, 1#usize)]

/-- Journal invariant while `with_saved_decls` is active:
on the exclusive path, one inner undo frame (`mapSnap s.env.decls`) sits atop the outer frames of
`ev.decls`; on the shared-`Arc` path, `ev` keeps ordinary `EnvJournaled` over the outer frames. -/
def EnvJournaledDuringSave (s : parse.Input) (saved : env.SavedDecls) (g : RepGhost)
    (ev : env.Environment) : Prop :=
  let snaps := g.marks.reverse.map (·.e0)
  match saved.map with
  | none =>
      Journaled ev.decls (snaps.map (fun e => mapSnap e.decls) ++ [mapSnap s.env.decls]) ∧
      (∀ e ∈ snaps, e.decls.flat = ev.decls.flat) ∧
      s.env.decls.flat = ev.decls.flat ∧
      Journaled ev.name_map (snaps.map fun e => mapSnap e.name_map) ∧
      (∀ e ∈ snaps, e.name_map.flat = ev.name_map.flat) ∧
      Journaled ev.name_intern (snaps.map fun e => mapSnap e.name_intern) ∧
      (∀ e ∈ snaps, e.name_intern.flat = ev.name_intern.flat) ∧
      (snaps ++ [ev]).Pairwise NamesPrefix
  | some _ =>
      EnvJournaled ev snaps

/-- Outer transaction, dependency-memo, reader-index, view, job, and save-state fields that the
callback inside `with_saved_decls` leaves untouched. -/
def OuterMarksUntouched (s₁ s₂ : parse.Input) : Prop :=
  s₂.transaction = s₁.transaction ∧
  s₂.dependencies = s₁.dependencies ∧
  s₂.dependency_undo = s₁.dependency_undo ∧
  s₂.views = s₁.views ∧
  s₂.names = s₁.names ∧
  s₂.levels = s₁.levels ∧
  s₂.exprs = s₁.exprs ∧
  s₂.base_verdicts = s₁.base_verdicts ∧
  s₂.jobs = s₁.jobs ∧
  s₂.recording_deps = s₁.recording_deps ∧
  s₂.root = s₁.root ∧
  s₂.threads = s₁.threads ∧
  s₂.env.written = s₁.env.written ∧
  s₂.env.saved_decls_undo = s₁.env.saved_decls_undo ∧
  s₂.env.decls_ledger.holders = s₁.env.decls_ledger.holders ∧
  s₂.env.names_ledger.holders = s₁.env.names_ledger.holders

/-- Non-spelling half of `CachedContextOK` (independent of `env` since `live = false`): holds from
`CachedContextOK` and from `ContextBuilt`, is preserved by every `refresh_context`, and suffices
for the post-restore `refresh_context _ false` of `with_saved_decls` to restore `CachedContextOK`. -/
def ContextWellFormed (inp : parse.Input) : Prop :=
  (∀ ev, KnownResolutions ev inp.context inp.context.known) ∧
  inp.context.live = false ∧
  inp.context.generation.val ≤ inp.generations.val

theorem ContextWellFormed.of_cached {inp : parse.Input} (hc : CachedContextOK inp) :
    ContextWellFormed inp := by
  obtain ⟨hkr, hlive, hgen, -⟩ := hc
  refine ⟨fun ev => ?_, hlive, hgen⟩
  intro i text o ht ho
  have h1 := hkr i text o ht ho
  have hres : synthetic.resolve ev inp.context text = synthetic.resolve inp.env inp.context text := by
    unfold synthetic.resolve
    simp only [hlive, Bool.false_eq_true, ↓reduceIte]
  exact hres.trans h1

theorem ContextWellFormed.of_built {inp : parse.Input} (hb : ContextBuilt inp) :
    ContextWellFormed inp := by
  obtain ⟨hnew, hgen⟩ := hb
  refine ⟨fun _ => knownResolutions_of_context_new hnew, ?_, hgen⟩
  unfold synthetic.Context.new at hnew
  obtain ⟨_, _, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  exact (congrArg synthetic.Context.live (Result.ok_injective hnew)).symm

/-- Active local-save predicate passed into the callback by `withSavedDeclsReply` (covering both
the exclusive undo path and the shared-`Arc` path). -/
def SavedDeclsActive (s : parse.Input) (saved : env.SavedDecls) (s₁ : parse.Input) : Prop :=
  s₁.transaction_failed = true ∧
  SavedDeclsMode s saved s₁.env ∧
  s₁.t = s.t ∧
  s₁.env.names = s.env.names ∧
  s₁.env.name_keys = s.env.name_keys ∧
  OuterMarksUntouched { s with env := s₁.env, transaction_failed := true } s₁

/-- Physical failed-state core while `with_saved_decls` holds a save (`Unleased` replaced by
`SavedDeclsMode` plus zero arena leases; preserves `compactNone` and `depsTail` for post-save
`RepPhysFailed` reconstruction). -/
structure RepPhysFailedDuringSave (s : parse.Input) (saved : env.SavedDecls)
    (s₂ : parse.Input) (rows₂ : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s₂.env rows₂
  keys : NameKeysOK s₂.env
  terms : TermsPhysOK s₂.t
  termNames : TermNamesIn s₂.t s₂.env.names
  envNames : EnvNamesIn rows₂ (arenaLen s₂.env.names)
  envHandles : EnvHandlesIn s₂.t rows₂
  quotValid : QuotKindValid rows₂
  unpacked : InputUnpacked s₂
  freshBase : s₂.t.scope.hints.packed = none ∧ s₂.t.scope.base_len = 0#usize
  compactNone : s₂.env.compact_name_intern = none
  depsTail : MemoTailClear s₂.dependencies
  saveMode : SavedDeclsMode s saved s₂.env
  namesUnleased : s₂.env.names_ledger.holders.val = [] ∧
    s₂.env.names.leases = 0#usize ∧ s₂.env.name_keys.leases = 0#usize
  termsUnleased :
    s₂.t.scope.packed.leases = 0#usize ∧
    s₂.t.scope.extra.leases = 0#usize ∧
    s₂.t.scope.level_args.leases = 0#usize ∧
    s₂.t.scope.wide_masks.leases = 0#usize ∧
    s₂.t.scope.nats.leases = 0#usize ∧
    s₂.t.scope.strs.leases = 0#usize ∧
    s₂.t.scope.free_bounds.leases = 0#usize ∧
    s₂.t.scope.hints.heads.leases = 0#usize ∧
    s₂.t.scope.hints.previous.leases = 0#usize ∧
    s₂.t.u.levels.leases = 0#usize ∧
    s₂.t.u.map.leases = 0#usize
  hintBasesUnpacked : HintBasesUnpacked s₂.t.scope.hints

theorem RepPhysFailedDuringSave.termsOnly {s s₂ : parse.Input} {saved : env.SavedDecls}
    {rows₂ : U32 → Option env.Decl} (h : RepPhysFailedDuringSave s saved s₂ rows₂) :
    TermsOnlyPhys s₂ where
  terms := h.terms
  termNames := h.termNames
  freshBase := h.freshBase
  termsUnleased := h.termsUnleased
  termsUnpacked := ⟨h.unpacked.1, h.unpacked.2.1, h.unpacked.2.2.1, h.unpacked.2.2.2.1,
    h.unpacked.2.2.2.2.1, h.unpacked.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.1,
    h.unpacked.2.2.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.2.2.1⟩
  hintBasesUnpacked := h.hintBasesUnpacked

/-- Failed core preserved by the callback inside `with_saved_decls` on `Err`, ready for
`env.Environment.discard_decls`. -/
def IndFailCoreDuringSave (s₀ s : parse.Input) (saved : env.SavedDecls)
    (k : Model.K) (g : RepGhost) (ctr : Nat) (s₁ s₂ : parse.Input) : Prop :=
  ArenasExtend s₀ s₂ ∧
  ArenasExtend s₁ s₂ ∧
  OuterMarksUntouched s₁ s₂ ∧
  ∃ rows₂,
    RepPhysFailedDuringSave s saved s₂ rows₂ ∧
    RepRowsForward s₂ k { g with rows := rows₂ } ∧
    EnvJournaledDuringSave s saved g s₂.env ∧
    RepCachesFailed s₂

/-- Body-level leaf spec for `saveDeclsReply` under `ArcReplyOK` with explicit entry preconditions
(`s.env.decls_ledger.holders.val = []` and `s.env.saved_decls_undo = 0#usize`, both from
`Unleased`): establishes `SavedDeclsMode` and `EnvJournaledDuringSave` on both the exclusive
(`reply.1 = some _`) and shared-`Arc` (`reply.1 = none`) branches. -/
theorem save_decls_reply_spec {s : parse.Input} {g : RepGhost} {reply : DeclMapReply}
    {saved : env.SavedDecls} {ev' : env.Environment}
    (hhold : s.env.decls_ledger.holders.val = [])
    (hundo : s.env.saved_decls_undo = 0#usize)
    (hrows : EnvRows s.env g.rows)
    (hjour : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hreply : ArcReplyOK s.env.decls reply)
    (hcall : saveDeclsReply s.env reply = .ok (saved, ev')) :
    SavedDeclsMode s saved ev' ∧
    EnvJournaledDuringSave s saved g ev' ∧
    EnvRows ev' g.rows ∧
    ev'.names = s.env.names ∧ ev'.name_keys = s.env.name_keys ∧
    ev'.written = s.env.written ∧ ev'.names_ledger = s.env.names_ledger ∧
    ev'.compact_name_intern = s.env.compact_name_intern := by
  sorry

/-- Releasing the sole reference to a ledger holder removes its entry. -/
private theorem mapLedger_release_singleton {ledger ledger' : env.MapLedger} {label : U64}
    (holders : ledger.holders.val = [(label, 1#usize)])
    (call : env.MapLedger.release ledger label = Result.ok ledger') : ledger'.holders.val = [] := by
  let inst := core.slice.index.SliceIndexUsizeSlice (U64 × Usize)
  have readEq : Slice.index_usize ledger.holders.slice 0#usize = Result.ok (label, 1#usize) := by
    have sliceVal : ledger.holders.slice.val = [(label, 1#usize)] := holders
    simp [Slice.index_usize, sliceVal]
  have lenEq : alloc.vec.Vec.len ledger.holders = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, holders]
  have entryEq : env.MapLedger.entry ledger label = Result.ok (some 0#usize) := by
    show Kernel.env.MapLedger.entry_loop ledger label 0#usize = _
    rw [Kernel.env.MapLedger.entry_loop.eq_def, lenEq]
    rw [ite_eq_left (show 0#usize < 1#usize by decide)]
    change Std.bind (Slice.index_usize ledger.holders.slice 0#usize) _ = _
    rw [readEq, bind_ok]
    simp
  let write (p : U64 × Usize) : alloc.vec.Vec (U64 × Usize) :=
    { slice := Slice.set ledger.holders.slice 0#usize p }
  have mutEq : alloc.vec.Vec.index_mut inst ledger.holders 0#usize = Result.ok ((label, 1#usize), write) := by
    unfold alloc.vec.Vec.index_mut
    change Std.bind (Slice.index_mut_usize ledger.holders.slice 0#usize) _ = _
    unfold Slice.index_mut_usize
    simp only [readEq, bind_tc_ok, bind_ok]
    rfl
  have subEq : lift (Usize.wrapping_sub 1#usize 1#usize) = Result.ok 0#usize := by
    change Result.ok ((1#usize).wrapping_sub 1#usize) = _
    congr 1
    apply UScalar.eq_of_val_eq
    simp [UScalar.wrapping_sub_val_eq]
    have sizePositive : 0 < Usize.size := by
      rw [Usize.size]
      exact Nat.pow_pos (by decide)
    rw [show 1 + (Usize.size - 1) = Usize.size by omega, Nat.mod_self]
  let updated := write (label, 0#usize)
  have updatedVal : updated.val = [(label, 0#usize)] := by
    change (Slice.set ledger.holders.slice 0#usize (label, 0#usize)).val = _
    have sliceVal : ledger.holders.slice.val = [(label, 1#usize)] := holders
    simp [Slice.set, Slice.setAtNat, sliceVal]
  have checkEq : alloc.vec.Vec.index inst updated 0#usize = Result.ok (label, 0#usize) := by
    change Slice.index_usize updated.slice 0#usize = _
    have sliceVal : updated.slice.val = [(label, 0#usize)] := updatedVal
    simp [Slice.index_usize, sliceVal]
  unfold env.MapLedger.release at call
  simp only [entryEq, core.option.Option.expect, ofOption, bind_ok] at call
  change Std.bind (alloc.vec.Vec.index_mut inst ledger.holders 0#usize) _ = _ at call
  rw [mutEq, bind_ok] at call
  change Std.bind (lift (Usize.wrapping_sub 1#usize 1#usize)) _ = _ at call
  rw [subEq, bind_ok] at call
  change Std.bind (alloc.vec.Vec.index inst updated 0#usize) _ = _ at call
  rw [checkEq, bind_ok] at call
  change (if 0#usize = 0#usize then _ else _) = _ at call
  rw [ite_eq_left rfl] at call
  obtain ⟨⟨_, remaining⟩, removed, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective finish
  change remaining.val = []
  let singleton := alloc.vec.Vec.from [(label, 0#usize)] (by
    rw [← updatedVal]
    exact updated.property)
  have updatedEq := alloc.vec.Vec.ext updated singleton updatedVal
  change alloc.vec.Vec.swap_remove alloc.alloc.Global updated 0#usize = _ at removed
  rw [updatedEq] at removed
  unfold alloc.vec.Vec.swap_remove at removed
  simp [singleton, alloc.vec.Vec.from] at removed
  cases Result.ok_injective removed
  rfl

private theorem savedDeclsUndo_pred {before after out : Usize}
    (depth : after.val = before.val + 1)
    (pred : out = after.wrapping_sub 1#usize) : out = before := by
  rw [pred]
  apply UScalar.eq_of_val_eq
  change (UScalar.wrapping_sub after 1#usize).val = _
  rw [UScalar.wrapping_sub_val_eq, UScalar.size_UScalarTyUsize, depth]
  have bound : before.val < Usize.size := by scalar_tac
  rw [show before.val + 1 + (Usize.size - (1#usize).val) =
    before.val + Usize.size by simp; omega, Nat.add_mod, Nat.mod_self,
    Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt bound]

/-- Pure source lemma for `env.Environment.restore_decls` (`Funs.lean:74262-74292`, no
`Arc.get_mut` site): handles both `saved.map = none` (`Map.rollback`) and `saved.map = some map`
(`MapLedger.release` + swap back), restoring `EnvRows e' g.rows`, `EnvJournaled` (using the
original `hjour0` on the shared-`Arc` swap-back branch), and empty `decls_ledger.holders` /
`saved_decls_undo`. -/
theorem restore_decls_ok {s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rows₂ : U32 → Option env.Decl} {e' : env.Environment}
    (hhold : s.env.decls_ledger.holders.val = [])
    (hrows0 : EnvRows s.env g.rows)
    (hjour0 : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hact : SavedDeclsActive s saved s₁)
    (hp₂ : RepPhysFailedDuringSave s saved s₂ rows₂)
    (hjour₂ : EnvJournaledDuringSave s saved g s₂.env)
    (hcall : env.Environment.restore_decls s₂.env saved = .ok e') :
    EnvRows e' g.rows ∧
    EnvJournaled e' (g.marks.reverse.map (·.e0)) ∧
    e'.saved_decls_undo = s.env.saved_decls_undo ∧
    e'.decls_ledger.holders.val = [] ∧
    e'.names = s₂.env.names ∧ e'.name_keys = s₂.env.name_keys ∧
    e'.written = s₂.env.written ∧ e'.names_ledger = s₂.env.names_ledger ∧
    e'.compact_name_intern = s₂.env.compact_name_intern := by
  have mode := hp₂.saveMode.2
  unfold env.Environment.restore_decls at hcall
  cases path : saved.map with
  | none =>
    rw [path] at hcall mode
    obtain ⟨undoDepth, noHolders⟩ := mode
    obtain ⟨_, _, asserted⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨depth, depthEq, depthRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok asserted
    simp only [alloc.sync.Arc.make_mut, bind_ok] at depthRun
    obtain ⟨rolled, rollbackRun, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok depthRun
    cases Result.ok_injective finish
    have sameDepth := savedDeclsUndo_pred undoDepth (Result.ok_injective depthEq).symm
    rw [EnvJournaledDuringSave, path] at hjour₂
    obtain ⟨journal, flat, entryFlat, names, namesFlat, intern, internFlat, prefixes⟩ := hjour₂
    obtain ⟨restoredJournal, overlayEq, flatEq⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 journal rollbackRun
    have lookups : ∀ n, lookupDeclInMap rolled n = lookupDeclInMap s.env.decls n := fun n =>
      map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
        (congrArg Prod.fst overlayEq) (flatEq.trans entryFlat.symm) n
    refine ⟨hrows0.restore lookups rfl, ?_, sameDepth, noHolders, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨restoredJournal, fun e hm => (flat e hm).trans flatEq.symm,
      names, namesFlat, intern, internFlat, pairwise_snoc_replace prefixes rfl rfl⟩
  | some original =>
    rw [path] at hcall mode
    obtain ⟨depth, rfl, holder⟩ := mode
    obtain ⟨ledger, ledgerRun, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    have empty := mapLedger_release_singleton
      (ledger := { s₂.env.decls_ledger with label := saved.label }) holder ledgerRun
    cases Result.ok_injective finish
    rw [EnvJournaledDuringSave, path] at hjour₂
    obtain ⟨decls, declsFlat, _, _, _, _, _⟩ := hjour0
    obtain ⟨_, _, names, namesFlat, intern, internFlat, prefixes⟩ := hjour₂
    exact ⟨hrows0.restore (fun _ => rfl) rfl, ⟨decls, declsFlat,
      names, namesFlat, intern, internFlat, pairwise_snoc_replace prefixes rfl rfl⟩,
      depth, empty, rfl, rfl, rfl, rfl, rfl⟩

private theorem discardSavedEnv {s : parse.Input} {saved : env.SavedDecls} {g : RepGhost}
    {ev out : env.Environment} (mode : SavedDeclsMode s saved ev)
    (journal : EnvJournaledDuringSave s saved g ev)
    (call : env.Environment.discard_decls ev saved = Result.ok out) :
    out = { ev with decls := out.decls, decls_ledger := out.decls_ledger, saved_decls_undo := out.saved_decls_undo } ∧
    EnvAgrees out ev ∧ EnvJournaled out (g.marks.reverse.map (·.e0)) ∧
    out.saved_decls_undo = s.env.saved_decls_undo ∧ out.decls_ledger.holders.val = [] := by
  have branch := mode.2
  unfold env.Environment.discard_decls at call
  cases path : saved.map with
  | none =>
    rw [path] at call branch
    obtain ⟨depth, holders⟩ := branch
    obtain ⟨_, _, asserted⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨count, countEq, afterCount⟩ := Leap.Refinement.Fixpoint.bind_eq_ok asserted
    simp only [alloc.sync.Arc.make_mut, bind_ok] at afterCount
    obtain ⟨committed, commitRun, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok afterCount
    cases Result.ok_injective finish
    have sameDepth := savedDeclsUndo_pred depth (Result.ok_injective countEq).symm
    rw [EnvJournaledDuringSave, path] at journal
    obtain ⟨decls, declsFlat, _, names, namesFlat, intern, internFlat, chain⟩ := journal
    obtain ⟨decls', snap, flat⟩ := journaled_commit _ _ _ decls commitRun
    exact ⟨rfl, ⟨snap, flat, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨decls', fun e mem => (declsFlat e mem).trans flat.symm,
        names, namesFlat, intern, internFlat, pairwise_snoc_replace chain rfl rfl⟩,
      sameDepth, holders⟩
  | some original =>
    rw [path] at call branch
    obtain ⟨depth, _, holders⟩ := branch
    simp only [core.mem.drop, bind_ok] at call
    obtain ⟨ledger, release, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have empty := mapLedger_release_singleton holders release
    cases Result.ok_injective finish
    rw [EnvJournaledDuringSave, path] at journal
    obtain ⟨decls, declsFlat, names, namesFlat, intern, internFlat, chain⟩ := journal
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨decls, declsFlat, names, namesFlat, intern, internFlat, pairwise_snoc_replace chain rfl rfl⟩,
      depth, empty⟩

/-- Pure source lemma for `env.Environment.discard_decls` (`Funs.lean:74150-74171`, no
`Arc.get_mut` site): handles both `saved.map = none` (`Map.commit`) and `saved.map = some map`
(`drop` + `MapLedger.release`), restoring `EnvJournaled` and empty `decls_ledger.holders` /
`saved_decls_undo` while keeping `rows₂` (including `RepRowsForward`). -/
theorem discard_decls_err {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {e' : env.Environment}
    (hhold : s.env.decls_ledger.holders.val = [])
    (hcore0 : IndFailCore s₀ k g ctr s)
    (hact : SavedDeclsActive s saved s₁)
    (hcore₂ : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂)
    (hcall : env.Environment.discard_decls s₂.env saved = .ok e') :
    IndFailCore s₀ k g ctr { s₂ with env := e', transaction_failed := s.transaction_failed } := by
  obtain ⟨unfailed, _, _, initialPhys, _, initialMarks, _⟩ := hcore0
  obtain ⟨fromRoot, fromSave, preserved, rows, middlePhys, forward, journal, caches⟩ := hcore₂
  obtain ⟨shape, agrees, journal, depth, holders⟩ := discardSavedEnv middlePhys.saveMode journal hcall
  let out := { s₂ with env := e', transaction_failed := s.transaction_failed }
  have names : e'.names = s₂.env.names := by
    have field := congrArg env.Environment.names shape
    exact field
  have keys : e'.name_keys = s₂.env.name_keys := by
    have field := congrArg env.Environment.name_keys shape
    exact field
  have nameMap : e'.name_map = s₂.env.name_map := by
    have field := congrArg env.Environment.name_map shape
    exact field
  have intern : e'.name_intern = s₂.env.name_intern := by
    have field := congrArg env.Environment.name_intern shape
    exact field
  have namesLedger : e'.names_ledger = s₂.env.names_ledger := by
    have field := congrArg env.Environment.names_ledger shape
    exact field
  have cacheEq : e'.checking_cache = s₂.env.checking_cache := by
    have field := congrArg env.Environment.checking_cache shape
    exact field
  have compact : e'.compact_name_intern = s₂.env.compact_name_intern :=
    by
      have field := congrArg env.Environment.compact_name_intern shape
      exact field
  have written : e'.written = s₂.env.written := by
    have field := congrArg env.Environment.written shape
    exact field
  have keyOK : NameKeysOK e' :=
    Layered.Session.NameKeysOK.congr_names middlePhys.keys names nameMap keys intern
  have saveDepth : s.env.saved_decls_undo = 0#usize :=
    initialPhys.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨packed, extra, args, mask, nats, strs, free, heads, prev, levels, map⟩ :=
    middlePhys.termsUnleased
  have physical : RepPhysFailed out rows := by
    refine ⟨middlePhys.envRows.agree agrees (.inr cacheEq), keyOK,
      middlePhys.terms, ?_, ?_, middlePhys.envHandles, middlePhys.quotValid, ?_,
      middlePhys.freshBase, compact.trans middlePhys.compactNone, ?_, middlePhys.depsTail,
      middlePhys.hintBasesUnpacked⟩
    · exact names.symm ▸ middlePhys.termNames
    · exact names.symm ▸ middlePhys.envNames
    · simpa only [InputUnpacked, out, names, keys, nameMap, intern, agrees.2.1] using middlePhys.unpacked
    · exact ⟨holders, by rw [namesLedger]; exact middlePhys.namesUnleased.1,
        by rw [names]; exact middlePhys.namesUnleased.2.1,
        by rw [keys]; exact middlePhys.namesUnleased.2.2,
        packed, extra, args, mask, nats, strs, free, heads, prev, levels, map, depth.trans saveDepth⟩
  have keep : ArenasExtend s₂ out := by
    simpa only [ArenasExtend, NamesPrefix, out, names, keys] using ArenasExtend.refl s₂
  obtain ⟨_, _, termsAtSave, namesAtSave, keysAtSave, start⟩ := hact
  have grow : ArenasExtend s s₂ := by
    simpa only [ArenasExtend, NamesPrefix, termsAtSave, namesAtSave, keysAtSave] using fromSave
  obtain ⟨tran0, deps0, undo0, views0, ni0, li0, ei0, base0, _, _, root0, threads0, _, _, _, _⟩ := start
  obtain ⟨tran, deps, undo, views, ni, li, ei, base, _, _, root, threads, _, _, _, _⟩ := preserved
  have growOut := grow.trans keep
  have nameChain := pairwise_snoc_extend initialMarks.nameChain growOut.2.1
  have termChain : (g.marks.reverse.map (·.inpC.t) ++ [out.t]).Pairwise TermsPrefix := by
    obtain ⟨before, _, after⟩ := List.pairwise_append.mp initialMarks.chain
    refine List.pairwise_append.mpr ⟨before, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    exact (after x hx s.t (List.mem_singleton_self _)).trans growOut.1
  have marks : RepMarks out k { g with rows := rows } ctr := by
    refine ⟨initialMarks.mark, initialMarks.views.congr (views.trans views0) (root.trans root0),
      ?_, (tran.trans tran0).trans initialMarks.transaction, initialMarks.parents,
      initialMarks.owners, journal, termChain, nameChain, ?_, ?_, initialMarks.depUndoDesc,
      initialMarks.outermostUndo, ?_, ⟨initialMarks.model.lenEq, initialMarks.model.markBounds, initialMarks.model.markDesc,
        initialMarks.model.markRows, initialMarks.model.markChecked⟩⟩
    · dsimp [out]
      rw [ni.trans ni0, li.trans li0, ei.trans ei0]
      exact initialMarks.readers
    · intro m hm
      have mark := initialMarks.depUndo m hm
      unfold DepUndoAt at mark ⊢
      dsimp [out]
      rw [deps.trans deps0, undo.trans undo0]
      exact mark
    · intro hm
      dsimp [out]
      rw [undo.trans undo0]
      exact initialMarks.outermost hm
    · intro m hm
      obtain ⟨b, r, t⟩ := initialMarks.constant m hm
      exact ⟨b.trans (base.trans base0).symm, r.trans (root.trans root0).symm,
        t.trans (threads.trans threads0).symm⟩
  have cache : RepCachesFailed out := by
    refine ⟨?_, caches.constant.1, written.trans caches.constant.2⟩
    exact caches.baseHolder.grow keep.2.2.1 keep.2.2.2.1
      (IndexExtends.of_extends keep.2.2.2.2.2) (IndexExtends.of_extends keep.2.2.2.2.1)
      (fun n d read => ⟨d, (lookupDeclInMap_agree agrees n).trans read, RowKept.refl d⟩)
  refine ⟨unfailed, fromRoot.trans keep, rows, physical, ?_, marks, cache⟩
  intro r hr
  obtain ⟨n, raw, present, denotes⟩ := forward r hr
  exact ⟨n, raw, present, denotes.mono keep⟩


/-- Body-level monadic unfolding of `parse.Input.with_saved_decls` at a single `Arc::get_mut` reply
(`Funs.lean:122418-122440`). -/
def withSavedDeclsReply {α : Type} (reply : DeclMapReply)
    (f : parse.Input → Result ((core.result.Result α (error_ast.Error error.Diagnostic)) ×
      parse.Input))
    (s : parse.Input) :
    Result ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input) := do
  let (saved, e) ← saveDeclsReply s.env reply
  let (r, s1) ← f { s with env := e, transaction_failed := true }
  let s1 := { s1 with transaction_failed := s.transaction_failed }
  match r with
  | .Ok _ =>
    let e1 ← env.Environment.restore_decls s1.env saved
    let s2 ← parse.views.Input.refresh_context { s1 with env := e1 } false
    Result.ok (r, s2)
  | .Err _ =>
    let e1 ← env.Environment.discard_decls s1.env saved
    Result.ok (r, { s1 with env := e1 })

private theorem save_decls_at_device (ev : env.Environment) :
    env.Environment.save_decls ev = saveDeclsReply ev (deviceReply ev) := by
  unfold env.Environment.save_decls saveDeclsReply deviceReply
  rw [alloc.sync.Arc.get_mut.eq_source]
  simp [alloc.sync.Arc.get_mut.source]

private theorem saved_decls_uncurry {α β γ : Type} (f : α → β → γ) :
    uncurry f = fun p => f p.1 p.2 := by
  funext p
  obtain ⟨a, b⟩ := p
  rfl

/-- Extraction pin: at `deviceReply`, `withSavedDeclsReply` equals `parse.Input.with_saved_decls`
(`Funs.lean:122418-122440`). -/
theorem with_saved_decls_eq_deviceReply {α F : Type}
    (inst : core.ops.function.FnOnce F parse.Input
      ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input))
    (s : parse.Input) (f : F) :
    withSavedDeclsReply (deviceReply s.env) (inst.call_once f) s =
      parse.Input.with_saved_decls inst s f := by
  unfold withSavedDeclsReply parse.Input.with_saved_decls
  rw [save_decls_at_device]
  simp only [parse.Input.guarded, core.mem.replace, saved_decls_uncurry]
  congr 1
  funext p
  change Std.bind _ _ = Std.bind (Std.bind _ _) _
  rw [Std.bind_assoc]
  simp only [bind_ok]
  congr 1

private theorem activateSavedDecls {s : parse.Input} {saved : env.SavedDecls}
    {ev : env.Environment} {reply : DeclMapReply}
    (empty : s.env.decls_ledger.holders.val = [])
    (zeroDepth : s.env.saved_decls_undo = 0#usize)
    (replyOK : ArcReplyOK s.env.decls reply)
    (call : saveDeclsReply s.env reply = .ok (saved, ev)) :
    SavedDeclsActive s saved { s with env := ev, transaction_failed := true } := by
  obtain ⟨o, back⟩ := reply
  cases o with
  | none =>
    have hb : back none = s.env.decls := replyOK.2 rfl
    unfold saveDeclsReply at call
    obtain ⟨⟨label, ledger⟩, hold, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    simp only [hb, lift, alloc.sync.Arc.clone, bind_ok] at call
    cases Result.ok_injective call
    have entry : env.MapLedger.entry s.env.decls_ledger s.env.decls_ledger.label = Result.ok none := by
      show Kernel.env.MapLedger.entry_loop s.env.decls_ledger s.env.decls_ledger.label 0#usize = _
      rw [Kernel.env.MapLedger.entry_loop.eq_def]
      have len : alloc.vec.Vec.len s.env.decls_ledger.holders = 0#usize := by
        apply UScalar.eq_of_val_eq
        simp [alloc.vec.Vec.len, empty]
      rw [len, ite_eq_right (by decide : ¬ (0#usize < 0#usize))]
    unfold env.MapLedger.hold at hold
    simp only [entry, bind_ok] at hold
    obtain ⟨holders, push, hold⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hold
    cases Result.ok_injective hold
    have singleton := Layered.Check.vec_push_val push
    rw [empty, List.nil_append] at singleton
    exact ⟨rfl, ⟨rfl, rfl, rfl, singleton⟩, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | some decls =>
    obtain ⟨heq, hb⟩ := replyOK.1 decls rfl
    change ∀ y, back (some y) = y at hb
    subst decls
    unfold saveDeclsReply at call
    obtain ⟨begun, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    simp only [hb, lift, bind_ok] at call
    cases Result.ok_injective call
    have depth : (s.env.saved_decls_undo.wrapping_add 1#usize).val = s.env.saved_decls_undo.val + 1 := by
      rw [zeroDepth]
      exact (Usize.wrapping_add_val_eq 0#usize 1#usize).trans (Nat.mod_eq_of_lt (1#usize : Usize).hSize)
    exact ⟨rfl, ⟨rfl, depth, empty⟩, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Body-level `with_saved_decls` on `.Err err` (both `Arc::get_mut` branches under `ArcReplyOK`):
`discard_decls` releases the local save and folds any inner undo frame into the enclosing
transaction journal, preserving `IndFailCore`. -/
theorem with_saved_decls_reply_err {α : Type} {reply : DeclMapReply}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {err : error_ast.Error error.Diagnostic}
    {f : parse.Input → Result ((core.result.Result α (error_ast.Error error.Diagnostic)) ×
      parse.Input)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hreply : ArcReplyOK s.env.decls reply)
    (hf : ∀ saved s₁, SavedDeclsActive s saved s₁ →
      ∀ s₂, f s₁ = .ok (.Err err, s₂) →
        IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂)
    (hcall : withSavedDeclsReply reply f s = .ok (.Err err, s')) :
    IndFailCore s₀ k g ctr s' := by
  have initial := hcore
  obtain ⟨_, _, _, phys, _⟩ := initial
  have empty := phys.unleased.1
  have depth := phys.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold withSavedDeclsReply at hcall
  obtain ⟨⟨saved, env⟩, save, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨result, middle⟩, run, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases result with
  | Ok x =>
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    exact nomatch (congrArg Prod.fst (Result.ok_injective hcall))
  | Err error =>
    obtain ⟨out, discard, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨sameError, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    cases sameError
    have active := activateSavedDecls empty depth hreply save
    exact discard_decls_err (s := s) (s₂ := middle) empty hcore active (hf _ _ active _ run) discard


/-- Body-level monadic unfolding of the monomorphized
`parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1`
(`Funs.lean:74366-74388`) at a single `Arc::get_mut` reply. -/
def withSavedDeclsGenAuxReply (reply : DeclMapReply) (s : parse.Input)
    (cap : inductive.generate_nested.closure_1) :
    Result ((core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)) × parse.Input × inductive.generate_nested.closure_1) := do
  let (checks, nested, inds, ctors, auxrecnames, recmap) := cap
  let (saved, e) ← saveDeclsReply s.env reply
  let (r, s1, checks1) ←
    inductive.generate_auxiliary { s with env := e, transaction_failed := true } checks nested
      inds ctors (alloc.vec.Vec.deref auxrecnames) (alloc.vec.Vec.deref recmap)
  let s1 := { s1 with transaction_failed := s.transaction_failed }
  match r with
  | .Ok _ =>
    let e1 ← env.Environment.restore_decls s1.env saved
    let s2 ← parse.views.Input.refresh_context { s1 with env := e1 } false
    Result.ok (r, s2, (checks1, nested, inds, ctors, auxrecnames, recmap))
  | .Err _ =>
    let e1 ← env.Environment.discard_decls s1.env saved
    Result.ok (r, { s1 with env := e1 }, (checks1, nested, inds, ctors, auxrecnames, recmap))

/-- Extraction pin: at `deviceReply`, `withSavedDeclsGenAuxReply` equals the extracted
monomorphized `with_saved_decls0Tuple...` (`Funs.lean:74366-74388`). -/
theorem with_saved_decls_gen_aux_eq_deviceReply
    (s : parse.Input) (cap : inductive.generate_nested.closure_1) :
    withSavedDeclsGenAuxReply (deviceReply s.env) s cap =
      parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap := by
  obtain ⟨checks, nested, inds, ctors, names, map⟩ := cap
  unfold withSavedDeclsGenAuxReply
  erw [parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_def]
  rw [save_decls_at_device]
  simp only [parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1,
    inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut6InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once,
    core.mem.replace, saved_decls_uncurry, Std.bind_assoc, bind_ok]
  congr 1

/-- Body-level spec for `withSavedDeclsGenAuxReply` (chaining `save_decls_reply_spec`,
`generate_auxiliary_sim`, and `restore_decls_ok` / `discard_decls_err`) across both
`Arc::get_mut` branches. -/
theorem with_saved_decls_gen_aux_reply_frame {s₀ s s' : parse.Input} {reply : DeclMapReply}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks checks' : nbe.Store} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {cap' : inductive.generate_nested.closure_1}
    (hcore : IndFailCore s₀ k g ctr s)
    (hp : RepPhysFailed s g.rows) (hm : RepMarks s k g ctr)
    (hc : Layered.Check.CachedContextOK s)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hnst : NestedWF nst s) (hwf : BlockInputsWF s inds.val ctors.val)
    (haux : ∀ n ∈ auxrecnames.val, n.val < arenaLen s.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ nst.inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ nst.ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ auxrecnames.val, FreshOfAccepted k s n))
    (hreply : ArcReplyOK s.env.decls reply)
    (hcall : withSavedDeclsGenAuxReply reply s (checks, nst, inds, ctors, auxrecnames, recmap) =
      .ok (r, s', cap')) :
    cap'.1 = checks' →
    ArenasExtend s s' ∧
    IndFailCore s₀ k g ctr s' ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ rec refl res idx rest, r = .Ok (rec, refl, res, idx, rest) →
      RepPhysFailed s' g.rows ∧ RepMarks s' k g ctr ∧ Layered.Check.CachedContextOK s' ∧
      res.val < arenaLen s'.t.u.levels ∧
      (∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) ∧
      (∀ d ∈ rest.val, DeclHandlesIn s'.t d ∧ DeclNamesIn (arenaLen s'.env.names) d)) := by
  sorry

/-! ### §2.2 S0–S5: Front checks, formers, constructors, and elimination -/

/-- S0 closedness check (`inductive.check_block_closed`, `.Generated`): read-only, establishes
closedness of all submitted former and constructor types. -/
theorem check_block_closed_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hcall : inductive.check_block_closed s inds ctors .Generated = .ok (.Ok ())) :
    (∀ ind ∈ inds.val, TermClosed s.t ind.d.ty) ∧
    (∀ ct ∈ ctors.val, TermClosed s.t ct.d.ty) := by
  sorry

/-! ### S0 literal check keeps the input up to its string-package flag

`check_block_literals` runs `check_string_literals` over the formers' and constructors' types and the
recursors' rules; each of those returns its input with only `string_package` possibly flipped
(`string_literal_support_sp`). `SPKept` is `SPOnly` in the argument order of the `Kept` frame, so these
proofs transpose the `*_kept` loop inductions of `Layered.Session.BlockSteps`. -/

/-- `b` differs from `a` only in its string-package flag. Definitionally `SPOnly b a`. -/
def SPKept (a b : parse.Input) : Prop := SPOnly b a

theorem SPKept.refl (a : parse.Input) : SPKept a a := SPOnly.refl a

theorem SPKept.trans {a b c : parse.Input} (h₁ : SPKept a b) (h₂ : SPKept b c) : SPKept a c :=
  SPOnly.trans h₂ h₁

theorem string_literal_support_spk {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : SPKept self self' :=
  string_literal_support_sp h

theorem check_string_literals_loop_spk (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → SPKept i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact SPKept.refl _ | exact string_literal_support_spk ‹_›)
    | exact ih _ _ _ h

theorem check_string_literals_spk {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = Result.ok (r, self')) : SPKept self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact SPKept.refl _
  · obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, -, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
    have hf := check_string_literals_loop_spk _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_spk :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      SPKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact SPKept.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_spk hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_spk (recs : alloc.vec.Vec inductive.Rec) (n : U32)
    (ps : alloc.vec.Vec U32) (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule)
    (b : Bool) (i4 : U32) (u pa : Bool) (id : Option (alloc.sync.Arc env.Identity))
    (all : alloc.vec.Vec U32) (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → SPKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact SPKept.refl _)
    | exact (check_string_literals_spk ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_spk ‹_›)

theorem check_block_literals_loop1_spk :
    ∀ iter (input : parse.Input) recs s,
      inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      SPKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact SPKept.refl _)
    | (cases Result.ok_injective h; exact check_string_literals_spk ‹_›)
    | exact (check_string_literals_spk ‹_›).trans (ih _ _ _ _ h)
    | (cases Result.ok_injective h; exact (check_string_literals_spk ‹_›).trans
        (check_block_literals_rules_spk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›))
    | exact (check_string_literals_spk ‹_›).trans
        ((check_block_literals_rules_spk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›).trans
          (ih _ _ _ _ h))

theorem check_block_literals_spk {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = Result.ok (r, input')) :
    SPKept input input' := by
  unfold inductive.check_block_literals at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact check_block_literals_loop0_spk _ _ _ ‹_›)
    | (cases Result.ok_injective h; exact (check_block_literals_loop0_spk _ _ _ ‹_›).trans
        (check_block_literals_loop1_spk _ _ _ _ ‹_›))

/-- `RepPhysFailed` reads no field but the projections of `t`, `env` and `dependencies`, so flipping
`string_package` keeps it. -/
theorem RepPhysFailed.of_stringPackage {s : parse.Input} {rows : U32 → Option env.Decl} {b : Bool}
    (h : RepPhysFailed s rows) : RepPhysFailed { s with string_package := b } rows :=
  ⟨h.envRows, h.keys, h.terms, h.termNames, h.envNames, h.envHandles, h.quotValid, h.unpacked,
   h.freshBase, h.compactNone, h.unleased, h.depsTail, h.hintBasesUnpacked⟩

/-- S0 literal check (`inductive.check_block_literals`, `.Generated`): mutates only
`s.string_package` (leaving `t`, `env`, `marks`, `checks`, and `jobs` unchanged). -/
theorem check_block_literals_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧ RepPhysFailed s' rows := by
  obtain ⟨sp, rfl⟩ := check_block_literals_spk hcall
  exact ⟨rfl, RepPhysFailed.of_stringPackage hp⟩

private theorem annotationBound {rows : U32 → Option env.Decl} {ck : check.Checker} {p pt : U32}
    (phys : EnginePhysOK rows ck.en) (call : check.Checker.annotation ck p = .ok pt) :
    pt.val < termLen ck.en.t.scope := by
  obtain ⟨_, value, _, localAt⟩ := annotation_ok phys.terms.terms.store.terms.store call
  exact (phys.terms.locals (pt, value) (List.mem_of_getElem? localAt)).1

private def ctorParamBounds (cap : inductive.check_ctor_param_domains.closure) (ck : check.Checker) :=
  ∀ p ∈ cap.2.1.val, p.val < termLen ck.en.t.scope

private theorem ctorParamDomainStep {rows : U32 → Option env.Decl}
    (cap : inductive.check_ctor_param_domains.closure) (ck : check.Checker)
    (i : Usize) (dom body : U32) (out : _) (bounds : ctorParamBounds cap ck)
    (run : inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cap (ck, i, dom, body) = .ok out)
    (hp : EnginePhysOK rows ck.en) (hdom : dom.val < termLen ck.en.t.scope) :
    CkStep rows ck out.2.1 ∧
      (∀ v, out.1 = .Ok (some v) → v.val < termLen out.2.1.en.t.scope) ∧
      ctorParamBounds out.2.2 out.2.1 := by
  unfold inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at run
  obtain ⟨np, params, c⟩ := cap
  reduce_lets run
  split at run
  · cases Result.ok_injective run
    exact ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, (fun _ no => by cases no), bounds⟩
  · obtain ⟨p, read, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    obtain ⟨pt, ann, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    have pb := bounds p (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val read))
    have ptb := annotationBound hp ann
    obtain ⟨choice, compared, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
    have route : match choice with
      | .inl mid => CkStep rows ck mid
      | .inr failure => CkStep rows ck failure.2.1 ∧ failure.2.2 = (np, params, c) ∧
          (∀ v, failure.1 ≠ .Ok (some v)) := by
      split at compared
      · obtain ⟨⟨r, mid⟩, infer, compared⟩ := Leap.Refinement.Fixpoint.bind_eq_ok compared
        obtain ⟨step, _⟩ := checker_infer_sort_step hp hdom infer
        cases r with
        | Err error => cases Result.ok_injective compared; exact ⟨step, rfl, fun _ eq => by cases eq⟩
        | Ok result => cases Result.ok_injective compared; exact step
      · cases Result.ok_injective compared
        exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
    cases choice with
    | inr failure =>
      cases Result.ok_injective run
      obtain ⟨step, capEq, impossible⟩ := route
      refine ⟨step, fun v eq => (impossible v eq).elim, ?_⟩
      rw [capEq]
      exact fun q mem => Nat.lt_of_lt_of_le (bounds q mem) (step.termLen_le hp)
    | inl mid =>
      obtain ⟨⟨r, final⟩, eq, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
      have le := route.termLen_le hp
      have step := route.trans (checker_defeq_step route.1
        (Nat.lt_of_lt_of_le hdom le) (Nat.lt_of_lt_of_le ptb le) eq)
      have bound {q : U32} (hq : q.val < termLen ck.en.t.scope) : q.val < termLen final.en.t.scope :=
        Nat.lt_of_lt_of_le hq (step.termLen_le hp)
      cases r with
      | Err error =>
        cases Result.ok_injective run
        exact ⟨step, (fun _ no => by cases no), fun q mem => bound (bounds q mem)⟩
      | Ok bit =>
        reduce_lets run
        split at run
        · cases Result.ok_injective run
          exact ⟨step, (fun v got => by cases got; exact bound pb),
            fun q mem => bound (bounds q mem)⟩
        · simp only [lift, bind_ok] at run
          iterate 8 obtain ⟨_, _, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
          cases Result.ok_injective run
          exact ⟨step, (fun _ no => by cases no), fun q mem => bound (bounds q mem)⟩

private theorem checkCtorParamDomainsLoop (params : Slice U32) (rows : U32 → Option env.Decl) (np : Usize) :
    ∀ (it : core.slice.iter.Iter inductive.Ctor) (ck : check.Checker) out,
      inductive.check_ctor_param_domains_loop params it ck np = .ok out →
      EnginePhysOK rows ck.en →
      (∀ c ∈ sliceRest it, CtorHandlesIn ck.en.t c) →
      (∀ p ∈ params.val, p.val < termLen ck.en.t.scope) →
      CkStep rows ck out.2 := by
  partial_induct inductive.check_ctor_param_domains_loop
  intro loop ih it ck out call hp hctors hps
  obtain ⟨⟨next, nextIt⟩, step, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest step
  cases next with
  | none =>
    cases Result.ok_injective call
    exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
  | some c =>
    have mem : c ∈ sliceRest it := List.mem_of_mem_head? head.symm
    obtain ⟨⟨r, mid⟩, telescope, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    erw [check.Checker.telescope.eq_def] at telescope
    obtain ⟨opened, _⟩ :=
      checker_telescope_loop_frame
        inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        ctorParamBounds (by
          intro cap cc i a b o hc hr hcphys ha _
          obtain ⟨⟨value, cc', cap'⟩, step, hr⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr
          cases Result.ok_injective hr
          exact ctorParamDomainStep cap cc i a b (value, cc', cap') hc step hcphys ha)
        (fun _ _ _ old phys step p hit => Nat.lt_of_lt_of_le (old p hit) (step.termLen_le phys))
        ck (np, params, c) _ c.d.ty (r, mid) telescope hp (hctors _ mem).1
        (by simp [alloc.vec.Vec.new]) hps
    cases r with
    | Err error => cases Result.ok_injective call; exact opened
    | Ok value =>
      apply opened.trans
      exact ih nextIt mid out call opened.1
        (fun c' hm => declHandlesIn_of_prefix (hctors c' (sliceRest_tail_mem tail hm))
          hp.terms.terms opened.1.terms.terms opened.2.1)
        (fun p hm => Nat.lt_of_lt_of_le (hps p hm) (opened.termLen_le hp))

/-- S2 constructor parameter domain comparison (`inductive.check_ctor_param_domains`). -/
theorem check_ctor_param_domains_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.check_ctor_param_domains ck ctors params np = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  unfold inductive.check_ctor_param_domains at hcall
  obtain ⟨it, iter, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iter
  cases Result.ok_injective iter
  exact checkCtorParamDomainsLoop params rows np _ ck (r, ck') hcall hp
    (by simpa [sliceRest] using hctors) hps

private def formerDeclarationsOut
    (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)) :
    parse.Input :=
  match out with
  | .inl s => s
  | .inr p => p.2

private theorem declareCheckedInductivesLoopPhys (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (names : Slice U32) (recursive : Bool) (res : U32) :
    ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s : parse.Input) out,
      inductive.declare_checked_inductives_loop inds ctors names it s recursive res = .ok out →
      ∀ rows, RepPhysFailed s rows →
      (∀ i ∈ sliceRest it.fst, IndHandlesIn s.t i ∧ IndNamesIn (arenaLen s.env.names) i) →
      (∀ n ∈ names.val, n.val < arenaLen s.env.names) →
      res.val < arenaLen s.t.u.levels →
      (∀ idx ∈ sliceRest it.snd, idx.val < arenaLen s.t.u.levels) →
      ∃ rows', ArenasExtend s (formerDeclarationsOut out) ∧ (formerDeclarationsOut out).t = s.t ∧
        RepPhysFailed (formerDeclarationsOut out) rows' ∧
        (∀ n d, rows n = some d → rows' n = some d) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih it s out call rows phys formers allNames resBound indices
  obtain ⟨⟨next, nextIt⟩, step, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases zip_slice_next step with ⟨rfl, _⟩ | ⟨ind, idx, rfl, fstRest, sndRest⟩
  · cases Result.ok_injective call
    exact ⟨rows, ArenasExtend.refl _, rfl, phys, fun _ _ h => h⟩
  · iterate 2 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨branch, choose, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    split at choose
    · obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact ⟨rows, ArenasExtend.refl _, rfl, phys, fun _ _ h => h⟩
    · obtain ⟨d, cloneDecl, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      iterate 2 obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      obtain ⟨identity, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      obtain ⟨first, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      obtain ⟨rowCtors, cloneCtors, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      obtain ⟨rowNames, copyNames, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      obtain ⟨⟨r, s₁⟩, insert, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
      cases r with
      | Err e =>
        cases Result.ok_injective choose
        cases Result.ok_injective call
        cases insert_decl_refused insert
        exact ⟨rows, ArenasExtend.refl _, rfl, phys, fun _ _ h => h⟩
      | Ok u =>
        cases u
        cases Result.ok_injective choose
        cases decl_clone_eq cloneDecl
        rw [vec_clone_ok (fun _ => rfl)] at cloneCtors
        cases Result.ok_injective cloneCtors
        rw [fstRest] at formers
        rw [sndRest] at indices
        obtain ⟨handles, goodNames⟩ := formers ind List.mem_cons_self
        let row : env.Decl := { ind.d with
          kind := .Inductive first.params ind.indices ind.ctors recursive ind.reflexive ind.nested rowNames res idx,
          identity := some identity }
        have insertRow : parse.Input.insert_decl s row = .ok (.Ok (), s₁) := insert
        have namesIn : DeclNamesIn (arenaLen s.env.names) row :=
          ⟨goodNames.1.1, goodNames.1.2.1, goodNames.2.1, fun n mem =>
            allNames n (Layered.Session.slice_to_vec_u32 copyNames ▸ mem)⟩
        have handlesIn : DeclHandlesIn s.t row := ⟨handles.1, resBound, indices idx List.mem_cons_self⟩
        obtain ⟨nextPhys, grow, absent⟩ := insert_decl_core_phys phys namesIn handlesIn
          (by intro tag h; cases h) insertRow
        obtain ⟨_, _, nameEq, _, _, _⟩ := env_insert_rows phys.envRows (insert_decl_env insertRow)
        have termEq : s₁.t = s.t := by rw [(insert_decl_frame insertRow).1]
        obtain ⟨rows', tailGrow, tailTerms, finalPhys, keep⟩ := ih nextIt s₁ out call _ nextPhys
          (fun i mem => by rw [termEq, nameEq]; exact formers i (List.mem_cons_of_mem _ mem))
          (fun n mem => by rw [nameEq]; exact allNames n mem)
          (termEq.symm ▸ resBound)
          (fun l mem => termEq.symm ▸ indices l (List.mem_cons_of_mem _ mem))
        refine ⟨rows', grow.trans tailGrow, tailTerms.trans termEq, finalPhys, ?_⟩
        intro n d hit
        have different : n ≠ row.name := by
          intro eq
          rw [eq, absent] at hit
          cases hit
        exact keep n d (by rw [Function.update_of_ne different]; exact hit)

/-- S3 temporary former installation (`inductive.declare_checked_inductives`): installs each former
as `Kind.Inductive` with no constructor or recursor rows yet, preserving `RepPhysFailed` and
`ArenasExtend` over an extended row map `rows'`. -/
theorem declare_checked_inductives_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hnames : ∀ n ∈ names.val, n.val < arenaLen s.env.names)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.declare_checked_inductives s inds ctors names recursive result indexLevels =
      .ok (r, s')) :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ inds.val.map (·.d.«name») → rows' n = some d) := by
  unfold inductive.declare_checked_inductives at hcall
  obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨opt, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases opt with
  | none =>
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact ⟨rows, ArenasExtend.refl _, rfl, hp, fun _ _ h _ => h⟩
  | some _ =>
    obtain ⟨it, iterCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    unfold core.slice.Slice.iter at iterCall
    cases Result.ok_injective iterCall
    obtain ⟨zip, zipCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at zipCall
    cases Result.ok_injective zipCall
    obtain ⟨out, step, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨rows', grow, terms, phys, keep⟩ := declareCheckedInductivesLoopPhys inds ctors names
      recursive result _ s out step rows hp (by simpa [sliceRest] using hwf.1)
      hnames hres (by simpa [sliceRest] using hidx)
    cases out <;> cases Result.ok_injective hcall <;>
      exact ⟨rows', grow, terms, phys, fun n d h _ => keep n d h⟩


/-- `TermStoreWF` out of the physical engine invariant. -/
theorem phys_termStoreWF {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hp : EnginePhysOK rows en) : TermStoreWF en.t.scope :=
  hp.terms.terms.store.terms.store

/-- Decoding out of the physical engine invariant. -/
theorem phys_decodes {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hp : EnginePhysOK rows en) :
    ∀ e : U32, e.val < termLen en.t.scope → ∃ raw, RawTermDenotes (termCell en.t.scope) e raw :=
  hp.terms.terms.store.terms.decodes

/-- A raw denotation puts its handle in the node table. -/
theorem rawDenotesCell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (h : RawTermDenotes nodes e r) : ∃ n, nodes e.val = some n := by
  cases h <;> first | exact ⟨_, by assumption⟩

/-- S4 gadget stripping (`inductive.unannotated`): strips unary/binary gadgets only on application
nodes (leaving `.pi`/`.sort`/`.free`/`.bound` terms unchanged, §2.7), preserving `EnginePhysOK`. -/
theorem unannotated_phys_frame {ck ck' : check.Checker} {ty ty' : U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.unannotated ck ty = .ok (ty', ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ty'.val < termLen ck'.en.t.scope := by
  have hw := phys_termStoreWF hp
  obtain ⟨g, hck, -, -, hloop⟩ := Layered.Check.unannotated_ok hw hcall
  subst hck
  refine ⟨hp, Layered.Check.TermsPrefix.refl _, rfl, ?_⟩
  obtain ⟨raw, hraw⟩ := phys_decodes hp ty hty
  obtain ⟨raw', hraw', -⟩ := hloop raw hraw
  obtain ⟨n, hn⟩ := rawDenotesCell hraw'
  exact termCell_some_lt hw.packed hn


private theorem termsMaxFormerFrame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {a b result : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (ha : a.val < arenaLen t.u.levels) (hb : b.val < arenaLen t.u.levels)
    (call : term.Terms.max t a b = .ok (result, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ result.val < arenaLen t'.u.levels := by
  obtain ⟨_, aEval⟩ := lvlEval_exists ht.levels a.val a rfl ha
  obtain ⟨_, bEval⟩ := lvlEval_exists ht.levels b.val b rfl hb
  obtain ⟨shape, levels, extend, eval⟩ := terms_max_ok ht.levels aEval bEval call
  have termBound : result.val < arenaLen t'.u.levels :=
    lvlEval_lt levels.mem eval
  unfold term.Terms.max at call
  obtain ⟨⟨index, u⟩, maxCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.max at maxCall
  obtain ⟨⟨_, arena, map⟩, make, maxCall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok maxCall
  obtain ⟨_, _, maxCall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok maxCall
  cases Result.ok_injective maxCall
  have named := (make_max_names ht.levels hn.levels make).2
  have phys : TermsPhysOK { t with u := { levels := arena, map := map } } :=
    ⟨ht.store.mono_levels extend levels.mem, levels, ht.inst.level_grow extend⟩
  have pre : TermsPrefix t { t with u := { levels := arena, map := map } } :=
    { Layered.Check.TermsPrefix.refl t with
      levels :=
        arenaVals_prefix_of_extends ht.levels.mem levels.mem extend }
  exact ⟨phys, ⟨named, hn.nodes⟩, pre, termBound⟩

private theorem checkerEnsureSortFormerStep {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (call : check.Checker.ensure_sort ck e = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ l, r = .Ok l → l.val < arenaLen ck'.en.t.u.levels := by
  unfold check.Checker.ensure_sort at call
  obtain ⟨⟨r0, mid⟩, whnf, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨step, bound⟩ := checker_whnf_step hp he whnf
  cases r0 with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨step, fun _ impossible => by cases impossible⟩
  | Ok head =>
    obtain ⟨s, deref, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
    cases Result.ok_injective deref
    obtain ⟨view, read, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have midPhys := step.1.terms.terms
    obtain ⟨_, raw⟩ := midPhys.store.terms.decodes head (bound head rfl)
    obtain ⟨_, cell⟩ := rawTermDenotes_cell raw
    have readCell := view_node_cell read cell
    cases view
    case «Sort» level =>
      cases Result.ok_injective call
      refine ⟨step, fun l equal => ?_⟩
      cases equal
      rw [readCell] at cell
      exact midPhys.store.terms.levelsIn _ _ cell
    all_goals
      iterate 6 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨step, fun _ impossible => by cases impossible⟩


private abbrev FormerTelescopeResult :=
  core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)

private abbrev FormerTelescopeOut :=
  (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32) ⊕
    (FormerTelescopeResult × check.Checker × alloc.vec.Vec U32)

private def formerExitChecker (out : FormerTelescopeOut) : check.Checker :=
  match out with
  | .inl p => p.2.2.2.1
  | .inr p => p.2.1

private def formerExitParams (out : FormerTelescopeOut) : alloc.vec.Vec U32 :=
  match out with
  | .inl p => p.2.2.2.2
  | .inr p => p.2.2

private theorem typeFormerTelescopeLoopFrame (ty : U32) (np : Usize) (first : Bool)
    (rows : U32 → Option env.Decl) :
    ∀ (ck : check.Checker) (params : alloc.vec.Vec U32) (head : U32)
      (count : Usize) (indexLevel : Option U32) (out : FormerTelescopeOut),
      inductive.type_former_telescope_loop ck ty np first params head count indexLevel = .ok out →
      EnginePhysOK rows ck.en → head.val < termLen ck.en.t.scope →
      (∀ p ∈ params.val, p.val < termLen ck.en.t.scope) →
      (∀ l, indexLevel = some l → l.val < arenaLen ck.en.t.u.levels) →
      CkStep rows ck (formerExitChecker out) ∧
        (∀ p ∈ (formerExitParams out).val, p.val < termLen (formerExitChecker out).en.t.scope) ∧
        match out with
        | .inl p => p.2.1.val < termLen p.2.2.2.1.en.t.scope ∧
            p.2.2.1.val < arenaLen p.2.2.2.1.en.t.u.levels
        | .inr p => ∀ value, p.1 ≠ .Ok value := by
  partial_induct inductive.type_former_telescope_loop
  intro loop ih ck params head count indexLevel out call hp headBound paramsBound indexBound
  have reflexive : CkStep rows ck ck := ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
  have keepParams {mid : check.Checker} (step : CkStep rows ck mid) :
      ∀ p ∈ params.val, p.val < termLen mid.en.t.scope :=
    fun p mem => Nat.lt_of_lt_of_le (paramsBound p mem) (step.termLen_le hp)
  have keepLevel {mid : check.Checker} (step : CkStep rows ck mid) {l : U32}
      (bound : l.val < arenaLen ck.en.t.u.levels) : l.val < arenaLen mid.en.t.u.levels :=
    Nat.lt_of_lt_of_le bound (terms_prefix_lens hp.terms.terms step.1.terms.terms step.2.1).2
  obtain ⟨store, deref, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
  cases Result.ok_injective deref
  obtain ⟨view, read, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have cell := view_node_spec read
  cases view
  case Pi domain body =>
    obtain ⟨domBound, bodyBound⟩ := pi_children_lt hp.terms.terms headBound cell
    obtain ⟨next, choose, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have nextSpec : match next with
      | .inl p => CkStep rows ck p.1 ∧
          (∀ x ∈ p.2.1.val, x.val < termLen p.1.en.t.scope) ∧
          (∀ l, p.2.2.1 = some l → l.val < arenaLen p.1.en.t.u.levels) ∧
          p.2.2.2.1.val < termLen p.1.en.t.scope ∧ p.2.2.2.2.val < termLen p.1.en.t.scope
      | .inr p => CkStep rows ck p.2 ∧ ∀ value, p.1 ≠ .Ok value := by
      split at choose
      · obtain ⟨action, select, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
        have actionSpec : match action with
          | .inl p => CkStep rows ck p.1 ∧ (∀ x ∈ p.2.1.val, x.val < termLen p.1.en.t.scope) ∧
              p.2.2.val < termLen p.1.en.t.scope
          | .inr p => CkStep rows ck p.2 ∧ ∀ value, p.1 ≠ .Ok value := by
          split at select
          · obtain ⟨⟨a, ck1⟩, strip, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
            obtain ⟨phys, pre, env, aBound⟩ := unannotated_phys_frame hp domBound strip
            have step1 : CkStep rows ck ck1 := ⟨phys, pre, env⟩
            obtain ⟨⟨r, ck2⟩, make, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
            obtain ⟨step2, makeBound⟩ := checker_checked_local_step phys aBound make
            have step := step1.trans step2
            cases r with
            | Err err => cases Result.ok_injective select; exact ⟨step, fun _ impossible => by cases impossible⟩
            | Ok p =>
              obtain ⟨params', pushed, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
              cases Result.ok_injective select
              have pBound := makeBound p rfl
              refine ⟨step, ?_, pBound⟩
              intro x hmem
              rw [Layered.Check.vec_push_val pushed, List.mem_append, List.mem_singleton] at hmem
              rcases hmem with old | rfl
              · exact keepParams step x old
              · exact pBound
          · obtain ⟨p, readParam, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
            obtain ⟨pt, ann, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
            have pBound : p.val < termLen ck.en.t.scope := by
              unfold alloc.vec.Vec.index at readParam
              exact paramsBound p (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val readParam))
            obtain ⟨_, value, _, localAt⟩ := annotation_ok hp.terms.terms.store.terms.store ann
            have ptBound := (hp.terms.locals (pt, value) (List.mem_of_getElem? localAt)).1
            obtain ⟨caseType, typeCall, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
            have typeStep : match caseType with
              | .inl ck' => CkStep rows ck ck'
              | .inr p => CkStep rows ck p.2 ∧ ∀ value, p.1 ≠ .Ok value := by
              split at typeCall
              · obtain ⟨⟨r, ck'⟩, infer, typeCall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok typeCall
                obtain ⟨step, _⟩ := checker_infer_sort_step hp domBound infer
                cases r with
                | Ok level => cases Result.ok_injective typeCall; exact step
                | Err err => cases Result.ok_injective typeCall; exact ⟨step, fun _ impossible => by cases impossible⟩
              · cases Result.ok_injective typeCall; exact reflexive
            obtain ⟨verdict, compare, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
            cases caseType with
            | inr saved =>
              cases Result.ok_injective compare
              cases Result.ok_injective select
              exact typeStep
            | inl ck1 =>
              have le1 := typeStep.termLen_le hp
              obtain ⟨⟨r, ck2⟩, defeq, compare⟩ := Leap.Refinement.Fixpoint.bind_eq_ok compare
              have step := typeStep.trans (checker_defeq_step typeStep.1
                (Nat.lt_of_lt_of_le domBound le1) (Nat.lt_of_lt_of_le ptBound le1) defeq)
              cases r with
              | Err err =>
                reduce_lets compare
                obtain ⟨_, branchRun, compare⟩ := Leap.Refinement.Fixpoint.bind_eq_ok compare
                cases Result.ok_injective branchRun
                cases Result.ok_injective compare
                reduce_lets select
                cases Result.ok_injective select
                exact ⟨step, fun _ impossible => by cases impossible⟩
              | Ok same =>
                reduce_lets compare
                obtain ⟨branch, branchRun, compare⟩ := Leap.Refinement.Fixpoint.bind_eq_ok compare
                split at branchRun
                · cases Result.ok_injective branchRun
                  cases Result.ok_injective compare
                  reduce_lets select
                  cases Result.ok_injective select
                  exact ⟨step, keepParams step, Nat.lt_of_lt_of_le pBound (step.termLen_le hp)⟩
                · obtain ⟨_, _, branchRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok branchRun
                  cases Result.ok_injective branchRun
                  cases Result.ok_injective compare
                  reduce_lets select
                  cases Result.ok_injective select
                  exact ⟨step, fun _ impossible => by cases impossible⟩
        obtain ⟨branch, branchRun, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
        cases action with
        | inr p =>
          cases Result.ok_injective branchRun
          cases Result.ok_injective choose
          exact actionSpec
        | inl p =>
          obtain ⟨mid, params', variableTerm⟩ := p
          cases Result.ok_injective branchRun
          cases Result.ok_injective choose
          obtain ⟨step, bounds, localBound⟩ := actionSpec
          exact ⟨step, bounds, fun l equal => keepLevel step (indexBound l equal),
            Nat.lt_of_lt_of_le bodyBound (step.termLen_le hp), localBound⟩
      · obtain ⟨⟨r, ck1⟩, infer, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
        obtain ⟨step1, inferBound⟩ := checker_infer_sort_step hp domBound infer
        cases r with
        | Err err => cases Result.ok_injective choose; exact ⟨step1, fun _ impossible => by cases impossible⟩
        | Ok l =>
          obtain ⟨⟨ck2, max⟩, maxCall, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
          have step2 : CkStep rows ck1 ck2 ∧ max.val < arenaLen ck2.en.t.u.levels := by
            cases indexLevel with
            | none => cases Result.ok_injective maxCall; exact ⟨⟨step1.1, Layered.Check.TermsPrefix.refl _, rfl⟩, inferBound l rfl⟩
            | some old =>
              obtain ⟨⟨bound, terms⟩, makeMax, maxCall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok maxCall
              cases Result.ok_injective maxCall
              obtain ⟨phys, names, pre, maxBound⟩ :=
                termsMaxFormerFrame step1.1.terms.terms step1.1.names.tNames
                  (keepLevel step1 (indexBound old rfl)) (inferBound l rfl) makeMax
              exact ⟨ckStep_withTerms step1.1 phys names pre, maxBound⟩
          have both := step1.trans step2.1
          obtain ⟨⟨a, ck3⟩, strip, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
          obtain ⟨phys, pre, env, aBound⟩ :=
            unannotated_phys_frame both.1 (Nat.lt_of_lt_of_le domBound (both.termLen_le hp)) strip
          have step3 : CkStep rows ck2 ck3 := ⟨phys, pre, env⟩
          obtain ⟨⟨p, ck4⟩, make, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
          obtain ⟨step4, pBound⟩ := checker_local_step phys aBound (fun _ impossible => by cases impossible) make
          cases Result.ok_injective choose
          have tail := step3.trans step4
          have step := both.trans tail
          refine ⟨step, keepParams step, ?_, Nat.lt_of_lt_of_le bodyBound (step.termLen_le hp), pBound⟩
          intro _ equal
          cases equal
          exact Nat.lt_of_lt_of_le step2.2 (terms_prefix_lens both.1.terms.terms tail.1.terms.terms tail.2.1).2
    obtain ⟨after, advance, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases next with
    | inr refused =>
      obtain ⟨error, after⟩ := refused
      cases Result.ok_injective advance
      reduce_lets call
      simp only [bind_ok] at call
      cases Result.ok_injective call
      exact ⟨nextSpec.1, keepParams nextSpec.1, nextSpec.2⟩
    | inl p =>
      obtain ⟨mid, params', index', body', variableTerm⟩ := p
      obtain ⟨step, paramsOK, indexOK, bodyOK, localOK⟩ := nextSpec
      reduce_lets advance
      obtain ⟨⟨nextHead, terms⟩, substCall, advance⟩ := Leap.Refinement.Fixpoint.bind_eq_ok advance
      obtain ⟨termPhys, termNames, pre, nextBound⟩ :=
        terms_subst_phys_frame step.1.terms.terms step.1.names.tNames bodyOK localOK substCall
      have substStep := ckStep_withTerms step.1 termPhys termNames pre
      obtain ⟨⟨r, nextChecker⟩, whnf, advance⟩ := Leap.Refinement.Fixpoint.bind_eq_ok advance
      obtain ⟨whnfStep, bound⟩ := checker_whnf_step substStep.1 nextBound whnf
      have tail := substStep.trans whnfStep
      have combined := step.trans tail
      have ⟨termLe, levelLe⟩ := terms_prefix_lens step.1.terms.terms tail.1.terms.terms tail.2.1
      have paramsOK' : ∀ p ∈ params'.val, p.val < termLen nextChecker.en.t.scope :=
        fun p mem => Nat.lt_of_lt_of_le (paramsOK p mem) termLe
      cases r with
      | Err error =>
        cases Result.ok_injective advance
        simp only [bind_ok] at call
        cases Result.ok_injective call
        exact ⟨combined, paramsOK', fun _ impossible => by cases impossible⟩
      | Ok head =>
        simp only [lift, bind_ok] at advance
        cases Result.ok_injective advance
        simp only [bind_ok] at call
        obtain ⟨final, paramsFinal, result⟩ := ih _ _ _ _ _ out call combined.1
          (bound head rfl) paramsOK' (fun l eq => Nat.lt_of_lt_of_le (indexOK l eq) levelLe)
        exact ⟨combined.trans final, paramsFinal, result⟩
  all_goals
    simp only [lift, bind_ok] at call
    cases Result.ok_injective call
    refine ⟨reflexive, paramsBound, headBound, ?_⟩
    cases indexLevel with
    | none => exact hp.terms.terms.levels.mem.some_lt hp.terms.terms.levels.zeroAt0
    | some l => exact indexBound l rfl

private theorem typeFormerTelescopeWithBounds {ck ck' : check.Checker}
    {ty : U32} {np : Usize} {first : Bool} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.type_former_telescope ck ty np first params = .ok (r, ck', params')) :
    CkStep rows ck ck' ∧
      (∀ p ∈ params'.val, p.val < termLen ck'.en.t.scope) ∧
      ∀ n e l, r = .Ok (n, e, l) → e.val < termLen ck'.en.t.scope ∧ l.val < arenaLen ck'.en.t.u.levels := by
  unfold inductive.type_former_telescope at hcall
  obtain ⟨⟨r0, mid⟩, whnf, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨step, bound⟩ := checker_whnf_step hp hty whnf
  have keep : ∀ p ∈ params.val, p.val < termLen mid.en.t.scope :=
    fun p mem => Nat.lt_of_lt_of_le (hps p mem) (step.termLen_le hp)
  cases r0 with
  | Err error => cases Result.ok_injective hcall; exact ⟨step, keep, fun _ _ _ impossible => by cases impossible⟩
  | Ok head =>
    obtain ⟨out, openLoop, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨frame, bounds, exitSpec⟩ := typeFormerTelescopeLoopFrame ty np first rows mid params head
      0#usize none out openLoop step.1 (bound head rfl) keep (fun _ impossible => by cases impossible)
    have total := step.trans frame
    cases out with
    | inl out =>
      obtain ⟨n, e, l, ck1, params1⟩ := out
      cases Result.ok_injective hcall
      exact ⟨total, bounds, fun _ _ _ accepted => by cases accepted; exact exitSpec⟩
    | inr out =>
      cases Result.ok_injective hcall
      exact ⟨total, bounds, fun n e l accepted => False.elim (exitSpec (n, e, l) accepted)⟩

/-- S2 former telescope (`inductive.type_former_telescope`): opens a former into parameter and
index locals via `Checker::whnf` + `unannotated` (`FormerOpensT`, §2.7), preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem type_former_telescope_frame {ck ck' : check.Checker}
    {ty : U32} {np : Usize} {first : Bool} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.type_former_telescope ck ty np first params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ p ∈ params'.val, p.val < termLen ck'.en.t.scope) := by
  obtain ⟨step, paramsOK, _⟩ := typeFormerTelescopeWithBounds hp hty hps hcall
  exact ⟨step.1, step.2.1, step.2.2, paramsOK⟩

private theorem checkTypeFormersLoopFrame (np : Usize) (rows : U32 → Option env.Decl) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (ck : check.Checker) (params : alloc.vec.Vec U32) (res : U32) (indices : alloc.vec.Vec U32) out,
      inductive.check_type_formers_loop it ck np params res indices = .ok out →
      EnginePhysOK rows ck.en →
      (∀ i ∈ it.iter.slice.val, IndHandlesIn ck.en.t i) →
      (∀ p ∈ params.val, p.val < termLen ck.en.t.scope) →
      res.val < arenaLen ck.en.t.u.levels →
      (∀ l ∈ indices.val, l.val < arenaLen ck.en.t.u.levels) →
      CkStep rows ck out.2.1 ∧ (∀ p ∈ out.2.2.val, p.val < termLen out.2.1.en.t.scope) ∧
      ∀ result levels, out.1 = .Ok (result, levels) →
        result.val < arenaLen out.2.1.en.t.u.levels ∧
        levels.val.length = indices.val.length + (it.iter.slice.val.length - it.iter.i) ∧
        ∀ l ∈ levels.val, l.val < arenaLen out.2.1.en.t.u.levels := by
  partial_induct inductive.check_type_formers_loop
  intro loop ih it ck params res indices out call hp formers paramsBound resBound indexBound
  obtain ⟨⟨next, nextIt⟩, iter, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases enumerate_next_cases' iter with ⟨done, rfl⟩ | ⟨fit, rfl, sameSlice, nextIndex, nextCount⟩
  · cases Result.ok_injective call
    refine ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, paramsBound, ?_⟩
    intro result levels accepted
    cases core.result.Result.Ok.inj accepted
    exact ⟨resBound, by omega, indexBound⟩
  · let i := it.iter.slice.val[it.iter.i]'fit
    have indBound := (formers i (List.getElem_mem fit)).1
    obtain ⟨⟨r0, ck1⟩, infer, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨step1, _⟩ := checker_infer_sort_step hp indBound infer
    have le1 := step1.termLen_le hp
    have params1OK : ∀ p ∈ params.val, p.val < termLen ck1.en.t.scope :=
      fun p mem => Nat.lt_of_lt_of_le (paramsBound p mem) le1
    cases r0 with
    | Err error => cases Result.ok_injective call; exact ⟨step1, params1OK, fun _ _ accepted => by cases accepted⟩
    | Ok value =>
      obtain ⟨⟨r1, ck2, params2⟩, telescope, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨step2, params2OK, telescopeOK⟩ := typeFormerTelescopeWithBounds step1.1
        (Nat.lt_of_lt_of_le indBound le1) params1OK telescope
      have steps := step1.trans step2
      cases r1 with
      | Err error => cases Result.ok_injective call; exact ⟨steps, params2OK, fun _ _ accepted => by cases accepted⟩
      | Ok triple =>
        obtain ⟨count, ty, indLvl⟩ := triple
        obtain ⟨tyBound, lvlBound⟩ := telescopeOK count ty indLvl rfl
        reduce_lets call
        obtain ⟨indices', push, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        split at call
        · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          cases Result.ok_injective call
          exact ⟨steps, params2OK, fun _ _ accepted => by cases accepted⟩
        · simp only [lift, bind_ok] at call
          split at call
          · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            cases Result.ok_injective call
            exact ⟨steps, params2OK, fun _ _ accepted => by cases accepted⟩
          · obtain ⟨⟨r2, ck3⟩, ensure, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            obtain ⟨step3, ensureBound⟩ := checkerEnsureSortFormerStep step2.1 tyBound ensure
            have step := steps.trans step3
            have phys := step.1
            obtain ⟨_, levelLe⟩ := terms_prefix_lens hp.terms.terms phys.terms.terms step.2.1
            obtain ⟨termLe3, levelLe3⟩ := terms_prefix_lens step2.1.terms.terms phys.terms.terms step3.2.1
            have params3OK : ∀ p ∈ params2.val, p.val < termLen ck3.en.t.scope :=
              fun p mem => Nat.lt_of_lt_of_le (params2OK p mem) termLe3
            have indexOK : ∀ l ∈ indices'.val, l.val < arenaLen ck3.en.t.u.levels := by
              intro l mem
              rw [Layered.Check.vec_push_val push, List.mem_append, List.mem_singleton] at mem
              rcases mem with prev | rfl
              · exact Nat.lt_of_lt_of_le (indexBound l prev) levelLe
              · exact Nat.lt_of_lt_of_le lvlBound levelLe3
            have nextFormers : ∀ ind ∈ nextIt.iter.slice.val, IndHandlesIn ck3.en.t ind := by
              intro ind mem
              rw [sameSlice] at mem
              exact declHandlesIn_of_prefix (formers ind mem) hp.terms.terms phys.terms.terms step.2.1
            have recurse {result : U32}
                (run : loop nextIt ck3 params2 result indices' = .ok out)
                (resOK : result.val < arenaLen ck3.en.t.u.levels) :
                CkStep rows ck out.2.1 ∧ (∀ p ∈ out.2.2.val, p.val < termLen out.2.1.en.t.scope) ∧
                ∀ result levels, out.1 = .Ok (result, levels) →
                  result.val < arenaLen out.2.1.en.t.u.levels ∧
                  levels.val.length = indices.val.length + (it.iter.slice.val.length - it.iter.i) ∧
                  ∀ l ∈ levels.val, l.val < arenaLen out.2.1.en.t.u.levels := by
              obtain ⟨tail, ps, resultOK⟩ := ih nextIt ck3 params2 result indices' out run phys
                nextFormers params3OK resOK indexOK
              refine ⟨step.trans tail, ps, ?_⟩
              intro lvl levels accepted
              obtain ⟨h, len, all⟩ := resultOK lvl levels accepted
              rw [Layered.Check.vec_push_val push, sameSlice, nextIndex] at len
              simp only [List.length_append, List.length_cons, List.length_nil] at len
              exact ⟨h, by omega, all⟩
            cases r2 with
            | Err error => cases Result.ok_injective call; exact ⟨step, params3OK, fun _ _ accepted => by cases accepted⟩
            | Ok level =>
              reduce_lets call
              split at call
              · exact recurse call (ensureBound level rfl)
              · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                split at call
                · exact recurse call (Nat.lt_of_lt_of_le resBound levelLe)
                · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                  cases Result.ok_injective call
                  exact ⟨step, params3OK, fun _ _ accepted => by cases accepted⟩

/-- S2 type formers (`inductive.check_type_formers`): infers every former type, checks shared
parameter domains across mutual members, returns `(resultLevel, indexLevels)`, and preserves
`EnginePhysOK` and `TermsPrefix`. -/
theorem check_type_formers_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {np : Usize} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.check_type_formers ck inds np params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ p ∈ params'.val, p.val < termLen ck'.en.t.scope) ∧
    (∀ res idxs, r = .Ok (res, idxs) →
      res.val < arenaLen ck'.en.t.u.levels ∧
      idxs.val.length = inds.val.length ∧
      ∀ l ∈ idxs.val, l.val < arenaLen ck'.en.t.u.levels) := by
  unfold inductive.check_type_formers at hcall
  obtain ⟨it, iterCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold core.slice.Slice.iter at iterCall
  cases Result.ok_injective iterCall
  obtain ⟨enu, enumerateCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at enumerateCall
  cases Result.ok_injective enumerateCall
  obtain ⟨step, paramsOK, lvlOK⟩ := checkTypeFormersLoopFrame np rows _ ck params 0#u32 _ (r, ck', params')
    hcall hp hinds hps (hp.terms.terms.levels.mem.some_lt hp.terms.terms.levels.zeroAt0)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  refine ⟨step.1, step.2.1, step.2.2, paramsOK, ?_⟩
  intro res idxs accepted
  simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val] using lvlOK res idxs accepted

/-- S4 source-level head exposure (`inductive.expose_head`): β/ζ/δ source steps only (refusing
unsafe/partial definitions and level-count mismatches, `ExposeStepT`), preserving `EnginePhysOK`. -/
theorem expose_head_phys_frame {ck ck' : check.Checker} {e : U32} {res : Option U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows) (he : e.val < termLen ck.en.t.scope)
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ e', res = some e' → e'.val < termLen ck'.en.t.scope := by
  let t := ck.en.t
  have ht := hp.terms.terms
  have hn := hp.names.tNames
  have noExposure (eq : (none, ck) = (res, ck')) :
      EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
      ∀ e', res = some e' → e'.val < termLen ck'.en.t.scope := by
    cases eq
    exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl, fun _ impossible => by cases impossible⟩
  have finish {head out : U32} {t₁ t₂ : term.Terms} {args : Slice U32}
      (h₁ : TermsPhysOK t₁) (n₁ : TermNamesIn t₁ ck.en.env.names) (p₁ : TermsPrefix t t₁)
      (headBound : head.val < termLen t₁.scope)
      (app : term.Terms.apps t₁ head args = .ok (out, t₂))
      (eq : (some out, { ck with en := { ck.en with t := t₂ } }) = (res, ck')) :
      EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
      ∀ e', res = some e' → e'.val < termLen ck'.en.t.scope := by
    cases eq
    obtain ⟨h₂, n₂, p₂, outBound⟩ := terms_apps_phys_frame h₁ n₁ app
    have step := ckStep_withTerms hp h₂ n₂ (p₁.trans p₂)
    exact ⟨step.1, step.2.1, step.2.2, fun _ result => by cases result; exact outBound headBound⟩
  unfold inductive.expose_head at hcall
  obtain ⟨⟨head, args⟩, spine, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  reduce_lets hcall
  obtain ⟨raw, read⟩ := ht.store.terms.decodes e he
  obtain ⟨argsOK, headRead, argsRead⟩ := terms_spine_spec read spine
  obtain ⟨store, deref, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
  cases Result.ok_injective deref
  obtain ⟨view, viewCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨_, cell⟩ := rawTermDenotes_cell headRead
  have fields := view_node_cell viewCall cell
  cases view <;> dsimp only at fields hcall
  all_goals try exact noExposure (Result.ok_injective hcall)
  case Const declName empty =>
    obtain ⟨packed, levels, us, packedAt, readLevels, argsLevels, rfl, isEmpty⟩ := fields
    have values := universeArgsOfList_toList argsLevels
    have rowRead := hp.names.envRows.map declName
    unfold lookupDeclInMap at rowRead
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, rowRead] at hcall
    cases rowAt : rows declName with
    | none => rw [rowAt] at hcall; exact noExposure (Result.ok_injective hcall)
    | some row =>
      rw [rowAt] at hcall
      simp only [lift, bind_ok] at hcall
      split at hcall
      · rename_i value hints kind
        obtain ⟨argsLevels, readArgs, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        have argsEq : argsLevels.data.val = levels := by
          by_cases noLevels : empty = true
          · simp only [noLevels] at readArgs
            rw [isEmpty noLevels]
            unfold smallvec.SmallVec.new at readArgs
            cases Result.ok_injective readArgs
            rfl
          · simp only [noLevels, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at readArgs
            unfold scope_backend.Storage.const_universe_args at readArgs
            simp only [lift, bind_ok] at readArgs
            obtain ⟨packed', load, readArgs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok readArgs
            have atHead := arenaCell_of_index (α := scope_backend.PackedNode) load
            rw [cast_usize_val, packedAt] at atHead
            cases atHead
            exact const_universe_args_spec ht.store.terms.store.level_args
              ht.store.terms.store.levelArgsBound readLevels readArgs
        by_cases isUnsafe : row.unsafe_ = true
        · simp only [isUnsafe, ↓reduceIte] at hcall
          exact noExposure (Result.ok_injective hcall)
        simp only [isUnsafe, ↓reduceIte] at hcall
        by_cases partialRow : row.«partial» = true
        · simp only [partialRow, ↓reduceIte] at hcall
          exact noExposure (Result.ok_injective hcall)
        simp only [partialRow, ↓reduceIte] at hcall
        obtain ⟨n, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        split at hcall
        · exact noExposure (Result.ok_injective hcall)
        · obtain ⟨ls, lsRead, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          have lsEq : ls.val = UniverseArgs.toList us := by
            unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at lsRead
            cases Result.ok_injective lsRead
            exact argsEq.trans values.symm
          have valueBound := (hh declName row rowAt).2
          rw [kind] at valueBound
          have levelsBound n (mem : n ∈ ls.val) : n.val < arenaLen t.u.levels :=
            ht.store.terms.levelsIn _ _ cell n (by rwa [← lsEq])
          obtain ⟨⟨f, mid⟩, instantiate, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨midPhys, midNames, pre, fBound⟩ :=
            terms_instantiate_levels_phys_frame ht hn valueBound levelsBound instantiate
          iterate 2 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨⟨_, _⟩, app, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          exact finish midPhys midNames pre fBound app (Result.ok_injective hcall)
      · exact noExposure (Result.ok_injective hcall)
  case Lam ty body =>
    rw [fields] at cell
    have headRaw := raw_inv cell headRead
    simp only [RawOfNode] at headRaw
    obtain ⟨_, _, _, _, bodyRead⟩ := headRaw
    obtain ⟨slice, sliceCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨first, splitCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases first with
    | none => exact noExposure (Result.ok_injective hcall)
    | some pair =>
      obtain ⟨arg, rest⟩ := pair
      reduce_lets hcall
      have sliceEq := args_deref argsOK sliceCall
      rw [← sliceEq, split_first_some splitCall] at argsRead
      obtain ⟨_, _, argRead, _, _⟩ := List.forall₂_cons_left_iff.mp argsRead
      obtain ⟨⟨f, mid⟩, substCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨midPhys, midNames, pre, fBound⟩ :=
        terms_subst_phys_frame ht hn (rawTermDenotes_lt ht.store.terms.store bodyRead)
          (rawTermDenotes_lt ht.store.terms.store argRead) substCall
      obtain ⟨⟨_, _⟩, app, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      exact finish midPhys midNames pre fBound app (Result.ok_injective hcall)
  case Let ty value body =>
    rw [fields] at cell
    have headRaw := raw_inv cell headRead
    simp only [RawOfNode] at headRaw
    obtain ⟨_, _, _, _, _, valueRead, bodyRead⟩ := headRaw
    obtain ⟨⟨f, mid⟩, substCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨midPhys, midNames, pre, fBound⟩ :=
      terms_subst_phys_frame ht hn (rawTermDenotes_lt ht.store.terms.store bodyRead)
        (rawTermDenotes_lt ht.store.terms.store valueRead) substCall
    iterate 2 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨⟨_, _⟩, app, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    exact finish midPhys midNames pre fBound app (Result.ok_injective hcall)

private theorem ckStep_envHandles {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    (phys : EnginePhysOK rows ck.en) (step : CkStep rows ck ck') (hh : EnvHandlesIn ck.en.t rows) :
    EnvHandlesIn ck'.en.t rows :=
  envHandlesIn_mono_terms phys.terms.terms.store.terms.store step.1.terms.terms.store.terms.store
    phys.terms.terms.levels.mem step.1.terms.terms.levels.mem hh step.2.1

private theorem stripArgumentDomain {ck ck' : check.Checker} {a a' : U32}
    {rows : U32 → Option env.Decl} (hp : EnginePhysOK rows ck.en)
    (bound : a.val < termLen ck.en.t.scope)
    (call : inductive.unannotated ck a = .ok (a', ck')) :
    CkStep rows ck ck' ∧ a'.val < termLen ck'.en.t.scope := by
  obtain ⟨phys, pre, env, outBound⟩ := unannotated_phys_frame hp bound call
  exact ⟨⟨phys, pre, env⟩, outBound⟩

private abbrev RecursiveArgumentResult :=
  core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)

private def RecursiveArgumentIn (ck : check.Checker) (r : RecursiveArgumentResult) : Prop :=
  ∀ head xs, r = .Ok (some (head, xs)) →
    head.val < termLen ck.en.t.scope ∧ ∀ x ∈ xs.val, x.val < termLen ck.en.t.scope

private theorem recursiveArgumentLoopFrame (inds : Slice inductive.Ind) (params levels : Slice U32)
    (rows : U32 → Option env.Decl) :
    ∀ (ck : check.Checker) (e : U32) (xs : alloc.vec.Vec U32) ev ctx r ck',
      inductive.recursive_argument_loop inds params levels ck e xs ev ctx = .ok (r, ck') →
      EnginePhysOK rows ck.en → e.val < termLen ck.en.t.scope →
      (∀ x ∈ xs.val, x.val < termLen ck.en.t.scope) →
      CkStep rows ck ck' ∧ RecursiveArgumentIn ck' r := by
  partial_induct inductive.recursive_argument_loop
  intro loop ih ck e xs ev ctx r ck' call hp he hxs
  obtain ⟨⟨reduced, mid⟩, whnf, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨step, reducedBound⟩ := checker_whnf_step hp he whnf
  obtain ⟨branch, chose, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have frame : match branch with
      | .inl out => CkStep rows ck out.2 ∧ RecursiveArgumentIn out.2 out.1
      | .inr out => CkStep rows ck out.1 ∧ out.2.1.val < termLen out.1.en.t.scope ∧
        ∀ x ∈ out.2.2.1.val, x.val < termLen out.1.en.t.scope := by
    cases reduced with
    | Err error =>
      cases Result.ok_injective chose
      exact ⟨step, fun _ _ impossible => by cases impossible⟩
    | Ok head =>
      have headBound := reducedBound head rfl
      obtain ⟨store, deref, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
      cases Result.ok_injective deref
      obtain ⟨view, read, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
      have spec := view_node_spec read
      cases view
      case Pi a b =>
        obtain ⟨ha, hb⟩ := pi_children_lt step.1.terms.terms headBound spec
        obtain ⟨⟨a', mid1⟩, stripped, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
        obtain ⟨strip, h'a⟩ := stripArgumentDomain step.1 ha stripped
        obtain ⟨⟨r1, mid2⟩, localCall, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
        obtain ⟨localStep, localBound⟩ := checker_checked_local_step strip.1 h'a localCall
        have steps := (step.trans strip).trans localStep
        cases r1 with
        | Err error =>
          cases Result.ok_injective chose
          exact ⟨steps, fun _ _ impossible => by cases impossible⟩
        | Ok x =>
          obtain ⟨xs', push, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
          obtain ⟨⟨e', t⟩, sub, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
          obtain ⟨phys, names, pre, outBound⟩ := terms_subst_phys_frame
            localStep.1.terms.terms localStep.1.names.tNames
            (Nat.lt_of_lt_of_le hb ((strip.trans localStep).termLen_le step.1))
            (localBound x rfl) sub
          cases Result.ok_injective chose
          have subStep := ckStep_withTerms localStep.1 phys names pre
          have all := steps.trans subStep
          refine ⟨all, outBound, ?_⟩
          intro y mem
          rw [Layered.Check.vec_push_val push, List.mem_append, List.mem_singleton] at mem
          rcases mem with prev | rfl
          · exact Nat.lt_of_lt_of_le (hxs y prev) (all.termLen_le hp)
          · exact Nat.lt_of_lt_of_le (localBound y rfl) (subStep.termLen_le localStep.1)
      all_goals
        obtain ⟨⟨app, after⟩, appCall, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
        cases (ind_app_frame step.1 headBound appCall).1
        obtain ⟨mapped, mapCall, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
        cases Result.ok_injective chose
        refine ⟨step, ?_⟩
        intro e' ys accepted
        cases app with
        | none =>
          simp only [core.option.Option.map] at mapCall
          cases Result.ok_injective mapCall
          cases accepted
        | some val =>
          simp only [core.option.Option.map] at mapCall
          obtain ⟨out, closureCall, mapCall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok mapCall
          cases Result.ok_injective mapCall
          erw [inductive.recursive_argument.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeVecU32PairU32VecU32.call_once.eq_def] at closureCall
          cases Result.ok_injective closureCall
          cases accepted
          exact ⟨headBound, fun y mem => Nat.lt_of_lt_of_le (hxs y mem) (step.termLen_le hp)⟩
  cases branch with
  | inl out => cases Result.ok_injective call; exact frame
  | inr out =>
    obtain ⟨next, e', xs', ev', ctx'⟩ := out
    obtain ⟨before, bound, all⟩ := frame
    obtain ⟨after, result⟩ := ih next e' xs' ev' ctx' r ck' call before.1 bound all
    exact ⟨before.trans after, result⟩

private theorem positiveLoopPhys (inds : Slice inductive.Ind) (params levels earlier : Slice U32)
    (arg : U32 × Usize) (names : alloc.vec.Vec U32) (rows : U32 → Option env.Decl) :
    ∀ (ck : check.Checker) (e : U32) (xs : alloc.vec.Vec U32) out,
      inductive.positive_loop inds params levels earlier ck e xs arg names = .ok out →
      EnginePhysOK rows ck.en → EnvHandlesIn ck.en.t rows → e.val < termLen ck.en.t.scope →
      (∀ x ∈ xs.val, x.val < termLen ck.en.t.scope) →
      CkStep rows ck out.2 ∧ RecursiveArgumentIn out.2 out.1 := by
  partial_induct inductive.positive_loop
  intro loop ih ck e xs out call hp hh he hxs
  obtain ⟨occurs, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨first, select, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have firstShape : match first with
      | .inl _ => True
      | .inr p => p.2 = ck ∧ p.1 = .Ok none := by
    split at select
    · cases Result.ok_injective select; trivial
    · iterate 2 obtain ⟨_, _, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
      split at select <;> cases Result.ok_injective select <;> first | exact ⟨rfl, rfl⟩ | trivial
  cases first with
  | inr out' =>
    cases Result.ok_injective call
    obtain ⟨same, none⟩ := firstShape
    rw [same, none]
    exact ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
  | inl unit =>
    obtain ⟨⟨contractum, mid⟩, expose, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨midPhys, midTerms, midEnv, contracted⟩ := expose_head_phys_frame hp hh he expose
    have midStep : CkStep rows ck mid := ⟨midPhys, midTerms, midEnv⟩
    have emid := Nat.lt_of_lt_of_le he (midStep.termLen_le hp)
    have xsMid : ∀ x ∈ xs.val, x.val < termLen mid.en.t.scope :=
      fun x mem => Nat.lt_of_lt_of_le (hxs x mem) (midStep.termLen_le hp)
    obtain ⟨branch, choose, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have frame : match branch with
        | .inl p => CkStep rows mid p.1 ∧ p.2.1.val < termLen p.1.en.t.scope ∧
          ∀ x ∈ p.2.2.val, x.val < termLen p.1.en.t.scope
        | .inr p => CkStep rows mid p.2 ∧ RecursiveArgumentIn p.2 p.1 := by
      cases contractum with
      | some head =>
        obtain ⟨⟨r, budget⟩, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
        have step : CkStep rows mid { mid with en := { mid.en with budget } } := by
          refine ⟨⟨?_, ?_⟩, Layered.Check.TermsPrefix.refl _, rfl⟩
          · exact ⟨midPhys.terms.terms, midPhys.terms.storeTerms, midPhys.terms.locals, midPhys.terms.frozen,
              midPhys.terms.failureExpr⟩
          · exact ⟨midPhys.names.tNames, midPhys.names.storeNames, midPhys.names.envRows, midPhys.names.envNames,
              midPhys.names.keys, midPhys.names.known, midPhys.names.ctxNames, midPhys.names.params,
              midPhys.names.failureNames⟩
        cases r with
        | Err error => cases Result.ok_injective choose; exact ⟨step, fun _ _ impossible => by cases impossible⟩
        | Ok value => cases Result.ok_injective choose; exact ⟨step, contracted head rfl, xsMid⟩
      | none =>
        obtain ⟨store, deref, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
        cases Result.ok_injective deref
        obtain ⟨view, read, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
        have cell := view_node_spec read
        cases view
        case Pi a b =>
          obtain ⟨domainBound, bodyBound⟩ := pi_children_lt midPhys.terms.terms emid cell
          obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
          split at choose
          · simp only [lift, bind_ok] at choose
            iterate 8 obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
            cases Result.ok_injective choose
            exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
          · obtain ⟨r, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
            cases r with
            | Err error =>
              cases Result.ok_injective choose
              exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
            | Ok done =>
              obtain ⟨⟨domain, ck1⟩, unannotated, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
              obtain ⟨step1, domainBound'⟩ := stripArgumentDomain midPhys domainBound unannotated
              obtain ⟨⟨localR, ck2⟩, create, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
              obtain ⟨step2, localBound⟩ := checker_checked_local_step step1.1 domainBound' create
              have opened := step1.trans step2
              cases localR with
              | Err error => cases Result.ok_injective choose; exact ⟨opened, fun _ _ impossible => by cases impossible⟩
              | Ok value =>
                obtain ⟨_, push, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
                obtain ⟨⟨term, store⟩, substitute, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
                obtain ⟨phys, named, pre, resultBound⟩ :=
                  terms_subst_phys_frame step2.1.terms.terms step2.1.names.tNames
                    (Nat.lt_of_lt_of_le bodyBound (opened.termLen_le midPhys))
                    (localBound value rfl) substitute
                cases Result.ok_injective choose
                have subStep := ckStep_withTerms step2.1 phys named pre
                have total := opened.trans subStep
                refine ⟨total, resultBound, ?_⟩
                intro x mem
                rw [Layered.Check.vec_push_val push, List.mem_append, List.mem_singleton] at mem
                rcases mem with prev | rfl
                · exact Nat.lt_of_lt_of_le (xsMid x prev) (total.termLen_le midPhys)
                · exact Nat.lt_of_lt_of_le (localBound x rfl) (subStep.termLen_le step2.1)
        all_goals
          obtain ⟨⟨app, after⟩, indApp, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
          cases (ind_app_frame midPhys emid indApp).1
          reduce_lets choose
          split at choose
          · obtain ⟨r, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
            cases r with
            | Err error =>
              cases Result.ok_injective choose
              exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
            | Ok done =>
              cases Result.ok_injective choose
              exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ accepted => by
                cases accepted; exact ⟨emid, xsMid⟩⟩
          · obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
            split at choose
            · simp only [lift, bind_ok] at choose
              iterate 9 obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
              cases Result.ok_injective choose
              exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
            · split at choose
              · simp only [lift, bind_ok] at choose
                iterate 8 obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
                cases Result.ok_injective choose
                exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
              · obtain ⟨r, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
                cases r with
                | Err error =>
                  cases Result.ok_injective choose
                  exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
                | Ok done =>
                  simp only [lift, bind_ok] at choose
                  iterate 8 obtain ⟨_, _, choose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok choose
                  cases Result.ok_injective choose
                  exact ⟨⟨midPhys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ _ impossible => by cases impossible⟩
    cases branch with
    | inr out' => cases Result.ok_injective call; exact ⟨midStep.trans frame.1, frame.2⟩
    | inl p =>
      obtain ⟨next, nextExpr, values⟩ := p
      obtain ⟨step, bound, all⟩ := frame
      have total := midStep.trans step
      obtain ⟨tail, result⟩ := ih next nextExpr values out call total.1
        (ckStep_envHandles hp total hh) bound all
      exact ⟨total.trans tail, result⟩

/-- S4 strict positivity walk (`inductive.positive`): establishes `FieldWalkAtT` and classifies
each constructor field as ordinary or recursive with its exit locals, preserving `EnginePhysOK`. -/
theorem positive_phys_frame {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels earlier : Slice U32}
    {xs : alloc.vec.Vec U32} {arg : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows) (he : e.val < termLen ck.en.t.scope)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hear : ∀ x ∈ earlier.val, x.val < termLen ck.en.t.scope)
    (hxs : ∀ x ∈ xs.val, x.val < termLen ck.en.t.scope)
    (hcall : inductive.positive ck e inds params levels earlier xs arg = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  unfold inductive.positive at hcall
  iterate 3 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨step, _⟩ := positiveLoopPhys inds params levels earlier arg _ rows ck e xs (r, ck')
    hcall hp hh he hxs
  exact ⟨step.1, step.2.1, step.2.2⟩



private abbrev CtorShapeVec := alloc.vec.Vec (Option (U32 × Usize))

private def capturedShapes (cap : inductive.check_ctor.closure) : CtorShapeVec :=
  let (_, _, _, _, _, _, _, _, _, _, _, shapes) := cap
  shapes

private def ctorShapesIn (ck : check.Checker) (shapes : CtorShapeVec) : Prop :=
  ∀ o ∈ shapes.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope

private def ctorCaptureIn (ck : check.Checker) (cap : inductive.check_ctor.closure) : Prop :=
  let (_, params, _, opened, _, _, _, _, _, _, _, shapes) := cap
  (∀ p ∈ params.val, p.val < termLen ck.en.t.scope) ∧
  (∀ p ∈ opened.val, p.val < termLen ck.en.t.scope) ∧ ctorShapesIn ck shapes

private theorem ctorCaptureIn_mono {ck ck' : check.Checker} {cap : inductive.check_ctor.closure}
    (bounds : ctorCaptureIn ck cap) (le : termLen ck.en.t.scope ≤ termLen ck'.en.t.scope) :
    ctorCaptureIn ck' cap := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := cap
  exact ⟨fun p mem => Nat.lt_of_lt_of_le (bounds.1 p mem) le,
    fun p mem => Nat.lt_of_lt_of_le (bounds.2.1 p mem) le,
    fun o mem e n shape => Nat.lt_of_lt_of_le (bounds.2.2 o mem e n shape) le⟩

private abbrev CtorCallbackOut :=
  core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker ×
    inductive.check_ctor.closure × (inductive.check_ctor.closure → inductive.check_ctor.closure) ×
    (inductive.check_ctor.closure → inductive.check_ctor.closure) ×
    (inductive.check_ctor.closure → inductive.check_ctor.closure) ×
    (inductive.check_ctor.closure → inductive.check_ctor.closure)

private def ctorCallbackFrame (rows : U32 → Option env.Decl) (ck : check.Checker)
    (out : CtorCallbackOut) : Prop :=
  let (r, ck', cap, _, _, _, back) := out
  CkStep rows ck ck' ∧
  (∀ x, r = .Ok (some x) → x.val < termLen ck'.en.t.scope) ∧
  ctorCaptureIn ck' cap ∧ ∀ arg, capturedShapes (back arg) = capturedShapes arg

private theorem ctorFieldInfoFrame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {a : U32} {params levels earlier : Slice U32} {inds : Slice inductive.Ind} {arg : U32 × Usize}
    {r : RecursiveArgumentResult} (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows)
    (ha : a.val < termLen ck.en.t.scope)
    (h : inductive.positive ck a inds params levels earlier (alloc.vec.Vec.new U32) arg = .ok (r, ck')) :
    CkStep rows ck ck' ∧ RecursiveArgumentIn ck' r := by
  unfold inductive.positive at h
  iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  exact positiveLoopPhys inds params levels earlier arg _ rows ck a _ (r, ck') h hp hh ha
    (by simp [alloc.vec.Vec.new])

private theorem ctorCallbackPhys {rows : U32 → Option env.Decl} {ck : check.Checker}
    (cap : inductive.check_ctor.closure) (count : Usize) (a binder : U32) (out : CtorCallbackOut)
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows) (ha : a.val < termLen ck.en.t.scope)
    (bounds : ctorCaptureIn ck cap)
    (call : inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cap (ck, count, a, binder) = .ok out) :
    ctorCallbackFrame rows ck out := by
  unfold inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at call
  obtain ⟨np, params, c, opened, res, fields, inds, levels, earlier, names, reflexive, shapes⟩ := cap
  reduce_lets call
  have keep {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)} {ck' : check.Checker}
      (step : CkStep rows ck ck') (no : ∀ x, r ≠ .Ok (some x)) :
      CkStep rows ck ck' ∧ (∀ x, r = .Ok (some x) → x.val < termLen ck'.en.t.scope) ∧
          ctorCaptureIn ck' (np, params, c, opened, res, fields, inds, levels, earlier, names, reflexive, shapes) := by
    exact ⟨step, fun x eq => (no x eq).elim, ctorCaptureIn_mono bounds (step.termLen_le hp)⟩
  have move {ck' : check.Checker} (step : CkStep rows ck ck') {x : U32}
      (h : x.val < termLen ck.en.t.scope) : x.val < termLen ck'.en.t.scope :=
    Nat.lt_of_lt_of_le h (step.termLen_le hp)
  split at call
  · obtain ⟨p, read, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨pt, ann, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have pb := bounds.1 p (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val read))
    obtain ⟨_, value, _, loc⟩ := annotation_ok hp.terms.terms.store.terms.store ann
    have ptb := (hp.terms.locals (pt, value) (List.mem_of_getElem? loc)).1
    obtain ⟨branch, chose, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have route : match branch with
        | .inl mid => CkStep rows ck mid
        | .inr failure => ctorCallbackFrame rows ck failure := by
      split at chose
      · obtain ⟨⟨r, mid⟩, infer, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
        obtain ⟨step, _⟩ := checker_infer_sort_step hp ha infer
        cases r with
        | Ok level => cases Result.ok_injective chose; exact step
        | Err error =>
          cases Result.ok_injective chose
          exact ⟨step, (fun _ impossible => by cases impossible), ctorCaptureIn_mono bounds (step.termLen_le hp),
            fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
      · cases Result.ok_injective chose
        exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
    cases branch with
    | inr failure => cases Result.ok_injective call; exact route
    | inl mid =>
      obtain ⟨⟨r, after⟩, defeq, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      have step := route.trans (checker_defeq_step route.1 (move route ha) (move route ptb) defeq)
      cases r with
      | Err error =>
        cases Result.ok_injective call
        obtain ⟨_, found, captured⟩ := keep step (r := .Err error) (fun _ impossible => by cases impossible)
        exact ⟨step, found, captured, fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
      | Ok bit =>
        reduce_lets call
        split at call
        · obtain ⟨opened', push, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          cases Result.ok_injective call
          refine ⟨step, (fun _ got => by cases got; exact move step pb), ?_,
            fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
          refine ⟨fun q mem => move step (bounds.1 q mem), ?_,
            fun o mem e n shape => move step (bounds.2.2 o mem e n shape)⟩
          intro q mem
          rw [Layered.Check.vec_push_val push, List.mem_append, List.mem_singleton] at mem
          rcases mem with prev | rfl
          · exact move step (bounds.2.1 q prev)
          · exact move step pb
        · simp only [lift, bind_ok] at call
          iterate 8 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          cases Result.ok_injective call
          exact ⟨step, (fun _ impossible => by cases impossible), ctorCaptureIn_mono bounds (step.termLen_le hp),
            fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
  · obtain ⟨⟨r, mid⟩, infer, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨first, _⟩ := checker_infer_sort_step hp ha infer
    cases r with
    | Err error =>
      cases Result.ok_injective call
      exact ⟨first, (fun _ impossible => by cases impossible), ctorCaptureIn_mono bounds (first.termLen_le hp),
        fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
    | Ok lv =>
      obtain ⟨isProp, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨branch, chose, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      have refusal : match branch with
          | .inl _ => True
          | .inr failure => ctorCallbackFrame rows ck failure := by
        split at chose
        · cases Result.ok_injective chose; trivial
        · obtain ⟨_, _, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
          split at chose
          · cases Result.ok_injective chose; trivial
          · simp only [lift, bind_ok] at chose
            iterate 8 obtain ⟨_, _, chose⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chose
            cases Result.ok_injective chose
            exact ⟨first, (fun _ impossible => by cases impossible), ctorCaptureIn_mono bounds (first.termLen_le hp),
              fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
      cases branch with
      | inr failure => cases Result.ok_injective call; exact refusal
      | inl u =>
        obtain ⟨status, select, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        have statusFrame : match status with
            | .inl (c', fields', finish, shape) =>
              c' = c ∧ fields' = fields ∧ CkStep rows ck finish ∧ RecursiveArgumentIn finish (.Ok shape)
            | .inr failure => ctorCallbackFrame rows ck failure := by
          cases fields with
          | Restored =>
            cases Result.ok_injective select
            exact ⟨rfl, rfl, first, fun _ _ impossible => by cases impossible⟩
          | Positive =>
            reduce_lets select
            have safe : EnvHandlesIn mid.en.t rows := ckStep_envHandles hp first hh
            split at select
            · obtain ⟨⟨r, next⟩, arg, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
              obtain ⟨step, shapeOK⟩ := recursiveArgumentLoopFrame inds params levels rows
                mid a _ _ _ r next arg first.1 (move first ha) (by simp [alloc.vec.Vec.new])
              cases r with
              | Err error =>
                cases Result.ok_injective select
                have total := first.trans step
                exact ⟨total, (fun _ impossible => by cases impossible), ctorCaptureIn_mono bounds (total.termLen_le hp),
                  fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
              | Ok value => cases Result.ok_injective select; exact ⟨rfl, rfl, first.trans step, shapeOK⟩
            · obtain ⟨⟨r, next⟩, arg, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
              obtain ⟨step, shapeOK⟩ := ctorFieldInfoFrame first.1 safe (move first ha) arg
              cases r with
              | Err error =>
                cases Result.ok_injective select
                have total := first.trans step
                exact ⟨total, (fun _ impossible => by cases impossible), ctorCaptureIn_mono bounds (total.termLen_le hp),
                  fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
              | Ok value => cases Result.ok_injective select; exact ⟨rfl, rfl, first.trans step, shapeOK⟩
        cases status with
        | inr failure => cases Result.ok_injective call; exact statusFrame
        | inl tuple =>
          obtain ⟨c', fields', next, shape⟩ := tuple
          obtain ⟨rfl, rfl, step, shapeOK⟩ := statusFrame
          reduce_lets call
          iterate 4 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          obtain ⟨⟨a', stripped⟩, unannot, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          obtain ⟨strip, h'a⟩ := stripArgumentDomain step.1 (move step ha) unannot
          obtain ⟨⟨x, cx⟩, localCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          obtain ⟨localStep, hx⟩ := checker_local_step strip.1 h'a (fun _ impossible => by cases impossible) localCall
          have middle := strip.trans localStep
          have beforeBind := step.trans middle
          cases shape with
          | none =>
            obtain ⟨shapes', pushShape, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            obtain ⟨opened', pushOpened, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            cases Result.ok_injective call
            refine ⟨beforeBind, (fun _ got => by cases got; exact hx), ?_,
              fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
            refine ⟨fun q mem => move beforeBind (bounds.1 q mem), ?_, ?_⟩
            · intro q mem
              rw [Layered.Check.vec_push_val pushOpened, List.mem_append, List.mem_singleton] at mem
              rcases mem with prev | rfl
              · exact move beforeBind (bounds.2.1 q prev)
              · exact hx
            · intro o mem e n has
              rw [Layered.Check.vec_push_val pushShape, List.mem_append, List.mem_singleton] at mem
              rcases mem with prev | rfl
              · exact move beforeBind (bounds.2.2 o prev e n has)
              · cases has
          | some args =>
            obtain ⟨family, xs⟩ := args
            reduce_lets call
            obtain ⟨binders, clone, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at clone
            cases Result.ok_injective clone
            obtain ⟨it, start, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
              core.slice.Slice.iter at start
            cases Result.ok_injective start
            obtain ⟨binders', added, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            have argsEq : (alloc.vec.Vec.deref binders').val = opened.val ++ xs.val := by
              have rest := ctor_binders_loop_ok _ _ _ added
              simp only [sliceRest, List.drop_zero] at rest
              have xsEq : xs.slice.val = xs.val := rfl
              rw [← xsEq, ← rest]
              simp [alloc.vec.Vec.deref]
            obtain ⟨⟨raw, cFinal⟩, bindCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            obtain ⟨familyBound, xsBound⟩ := shapeOK family xs rfl
            obtain ⟨bindStep, rawBound⟩ := checker_bind_step beforeBind.1
              (by
                intro y mem
                rw [argsEq, List.mem_append] at mem
                rcases mem with inside | inXs
                · exact move beforeBind (bounds.2.1 y inside)
                · exact Nat.lt_of_lt_of_le (xsBound y inXs) (middle.termLen_le step.1))
              (Nat.lt_of_lt_of_le familyBound (middle.termLen_le step.1)) bindCall
            have finish := beforeBind.trans bindStep
            obtain ⟨shapes', pushShape, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            obtain ⟨opened', pushOpened, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
            cases Result.ok_injective call
            refine ⟨finish, (fun _ got => by cases got; exact Nat.lt_of_lt_of_le hx (bindStep.termLen_le beforeBind.1)), ?_,
              fun arg => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := arg; rfl⟩
            refine ⟨fun q mem => move finish (bounds.1 q mem), ?_, ?_⟩
            · intro q mem
              rw [Layered.Check.vec_push_val pushOpened, List.mem_append, List.mem_singleton] at mem
              rcases mem with prev | rfl
              · exact move finish (bounds.2.1 q prev)
              · exact Nat.lt_of_lt_of_le hx (bindStep.termLen_le beforeBind.1)
            · intro o mem e n has
              rw [Layered.Check.vec_push_val pushShape, List.mem_append, List.mem_singleton] at mem
              rcases mem with prev | rfl
              · exact move finish (bounds.2.2 o prev e n has)
              · cases has
                exact rawBound


private abbrev CtorTelescopeResult :=
  core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)

private abbrev CtorTelescopeOut :=
  CtorTelescopeResult × check.Checker × inductive.check_ctor.closure ×
    (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
    (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
    (inductive.check_ctor.closure → Bool) × (inductive.check_ctor.closure → CtorShapeVec)

private def ctorTelescopeFrame (rows : U32 → Option env.Decl) (ck : check.Checker)
    (out : CtorTelescopeOut) : Prop :=
  let (r, ck', cap, _, _, _, back) := out
  CkStep rows ck ck' ∧
  ∀ vals e, r = .Ok (vals, e) → e.val < termLen ck'.en.t.scope ∧ ctorShapesIn ck' (back cap)

private theorem captureShapesIn {ck : check.Checker} {cap : inductive.check_ctor.closure}
    (h : ctorCaptureIn ck cap) : ctorShapesIn ck (capturedShapes cap) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := cap
  exact h.2.2

private theorem checkCtorTelescopeLoopFrame (rows : U32 → Option env.Decl) :
    ∀ (back back1 : inductive.check_ctor.closure → alloc.vec.Vec U32)
      (back2 : inductive.check_ctor.closure → Bool)
      (back3 : inductive.check_ctor.closure → CtorShapeVec)
      (ck : check.Checker) (cap : inductive.check_ctor.closure) (values : alloc.vec.Vec U32)
      (body : U32) (out : CtorTelescopeOut),
      check.Checker.telescope01check_ctorclosure_loop back back1 back2 back3 ck cap values body = .ok out →
      EnginePhysOK rows ck.en → EnvHandlesIn ck.en.t rows → body.val < termLen ck.en.t.scope →
      (∀ v ∈ values.val, v.val < termLen ck.en.t.scope) → ctorCaptureIn ck cap →
      (∀ c, back3 c = capturedShapes c) → ctorTelescopeFrame rows ck out := by
  partial_induct check.Checker.telescope01check_ctorclosure_loop
  intro loop ih back back1 back2 back3 ck cap values body out call hp hh hb hvalues hcap hback
  obtain ⟨np, params, c, opened, res, fields, inds, levels, earlier, names, reflexive, shapes⟩ := cap
  reduce_lets call
  obtain ⟨store, deref, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
  cases Result.ok_injective deref
  obtain ⟨view, read, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have cell := view_node_spec read
  cases view
  case Pi a b =>
    obtain ⟨ha, hb'⟩ := pi_children_lt hp.terms.terms hb cell
    obtain ⟨⟨dom, t⟩, sub, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨phys, namesOK, pre, domBound⟩ := terms_subst_many_phys_frame hp.terms.terms hp.names.tNames ha
      (fun p mem => hvalues p (by simpa [alloc.vec.Vec.deref] using mem)) sub
    have subStep := ckStep_withTerms hp phys namesOK pre
    obtain ⟨⟨r, next, cap', k0, k1, k2, k3⟩, callback, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨step, valueBound, capIn, backEq⟩ := ctorCallbackPhys _ _ _ _
      (r, next, cap', k0, k1, k2, k3) subStep.1 (ckStep_envHandles hp subStep hh) domBound
      (ctorCaptureIn_mono hcap (subStep.termLen_le hp)) callback
    have total := subStep.trans step
    have nextBack : ∀ cap1,
        back3 (np, params, c, opened, res, fields, inds, levels, earlier, names, reflexive, capturedShapes (k3 cap1)) =
          capturedShapes cap1 := by
      intro cap1
      exact (hback _).trans (backEq cap1)
    have valueKeep : ∀ x ∈ values.val, x.val < termLen next.en.t.scope :=
      fun x mem => Nat.lt_of_lt_of_le (hvalues x mem) (total.termLen_le hp)
    cases r with
    | Err error =>
      cases Result.ok_injective call
      exact ⟨total, fun _ _ impossible => by cases impossible⟩
    | Ok value =>
      cases value with
      | none =>
        obtain ⟨⟨rest, t'⟩, sub, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        obtain ⟨phys', names', pre', restBound⟩ := terms_subst_many_phys_frame
          total.1.terms.terms total.1.names.tNames (Nat.lt_of_lt_of_le hb (total.termLen_le hp))
          (fun p mem => valueKeep p (by simpa [alloc.vec.Vec.deref] using mem)) sub
        cases Result.ok_injective call
        have final := ckStep_withTerms total.1 phys' names' pre'
        refine ⟨total.trans final, fun _ _ got => ?_⟩
        cases got
        exact ⟨restBound, by
          change ctorShapesIn _ (back3 (np, params, c, opened, res, fields, inds, levels, earlier, names, reflexive, capturedShapes (k3 cap')))
          rw [nextBack]
          exact captureShapesIn (ctorCaptureIn_mono capIn (final.termLen_le total.1))⟩
      | some x =>
        obtain ⟨values', push, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        have nextValues : ∀ y ∈ values'.val, y.val < termLen next.en.t.scope := by
          intro y mem
          rw [Layered.Check.vec_push_val push, List.mem_append, List.mem_singleton] at mem
          rcases mem with prev | rfl
          · exact valueKeep y prev
          · exact valueBound y rfl
        have shapeBack : ∀ cap1, (fun c1 =>
            let (_, _, _, _, _, _, _, _, _, _, _, sh) := k3 c1
            back3 (np, params, c, opened, res, fields, inds, levels, earlier, names, reflexive, sh)) cap1 =
                capturedShapes cap1 := by
          intro cap1
          exact nextBack cap1
        obtain ⟨tail, exit⟩ := ih _ _ _ _ next cap' values' b out call total.1
          (ckStep_envHandles hp total hh) (Nat.lt_of_lt_of_le hb' (total.termLen_le hp))
          nextValues capIn shapeBack
        exact ⟨total.trans tail, exit⟩
  all_goals
    obtain ⟨⟨rest, t⟩, sub, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨phys, namesOK, pre, restBound⟩ := terms_subst_many_phys_frame hp.terms.terms hp.names.tNames hb
      (fun p mem => hvalues p (by simpa [alloc.vec.Vec.deref] using mem)) sub
    cases Result.ok_injective call
    have step := ckStep_withTerms hp phys namesOK pre
    refine ⟨step, fun _ _ got => ?_⟩
    cases got
    refine ⟨restBound, ?_⟩
    change ctorShapesIn _ (back3 (np, params, c, opened, res, fields, inds, levels, earlier, names, reflexive, shapes))
    erw [hback]
    exact captureShapesIn (ctorCaptureIn_mono hcap (step.termLen_le hp))

private abbrev CtorResult :=
  core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic)

private abbrev CtorTailOut := (CtorResult × check.Checker) ⊕ (Bool × check.Checker)

private theorem checkCtorTailChecker (inds : Slice inductive.Ind) :
    ∀ (ck : check.Checker) (c : inductive.Ctor) (result : U32) (fields : inductive.Fields) (np : Usize)
      (reflexive : Bool) (rf opened : alloc.vec.Vec U32) (shapes : alloc.vec.Vec (Option (U32 × Usize)))
      (values : alloc.vec.Vec U32) (ty : U32) (count idx : Usize) (indices : alloc.vec.Vec U32)
      (iter : core.slice.iter.Iter U32) (i : inductive.Ind) (s : Slice scope_backend.PackedNode)
      (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta) (e : env.Environment) (c1 : synthetic.Context)
      (s3 : Slice scope_backend.PackedNode) (s4 : Slice (Array U32 2#usize)) (s5 : Slice env.DeclMeta)
      (e1 : env.Environment) (c2 : synthetic.Context) (out : CtorTailOut),
      inductive.check_ctor_loop inds ck c result fields np reflexive rf opened shapes values ty count idx
        indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2 = .ok out →
        match out with
        | .inl (r, ck') => ck' = ck ∧ ∃ err, r = .Err err
        | .inr (_, ck') => ck' = ck := by
  partial_induct inductive.check_ctor_loop
  intro loop ih ck c result fields np reflexive rf opened shapes values ty count idx indices iter i s s1 s2 e c1
    s3 s4 s5 e1 c2 out call
  obtain ⟨⟨next, nextIt⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨branch, branchCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases branch with
  | inl result =>
    cases Result.ok_injective call
    unwind branchCall
    all_goals
      cases Result.ok_injective branchCall
      try exact ⟨rfl, _, rfl⟩
  | inr sum =>
    cases sum with
    | inl args =>
      have same : args.1 = ck := by
        unwind branchCall
        all_goals (cases Result.ok_injective branchCall <;> rfl)
      obtain ⟨nextCk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := args
      dsimp only at same
      subst nextCk
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
    | inr pair =>
      cases Result.ok_injective call
      unwind branchCall
      all_goals (cases Result.ok_injective branchCall <;> rfl)


/-- S4.4a `check_ctor`: validates a single constructor (universe sort, parameter domains,
`positive` field shapes, and return head), preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem check_ctor_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize)))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows) (hc : CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.check_ctor ck c inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ refl shapes, r = .Ok (refl, shapes) →
      ∀ o ∈ shapes.val, ∀ e n, o = some (e, n) → e.val < termLen ck'.en.t.scope := by
  unfold inductive.check_ctor at hcall
  obtain ⟨firstInd, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨init, mid⟩, infer, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨step, _⟩ := checker_infer_sort_step hp hc.1 infer
  cases init with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨step.1, step.2.1, step.2.2, fun _ _ impossible => by cases impossible⟩
  | Ok level =>
    obtain ⟨⟨bodyResult, opened, k0, k1, k2, k3⟩, telescope, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    erw [check.Checker.telescope01check_ctorclosure.eq_def] at telescope
    reduce_lets telescope
    obtain ⟨⟨tr, cc, cap, back0, back1, back2, back3⟩, runLoop, telescope⟩ := Leap.Refinement.Fixpoint.bind_eq_ok telescope
    have eq := Result.ok_injective telescope
    have shapesEq : back3 cap = capturedShapes k3 :=
      congrArg (fun (out : CtorTelescopeResult × check.Checker × inductive.check_ctor.closure ×
        inductive.check_ctor.closure × inductive.check_ctor.closure × inductive.check_ctor.closure) =>
        capturedShapes out.2.2.2.2.2) eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨eqR, eqC, _⟩ := eq
    rw [← eqR, ← eqC] at hcall
    have capIn : ctorCaptureIn mid (firstInd.params, params, c, alloc.vec.Vec.new U32, result, fields,
        inds, levels, alloc.vec.Vec.new U32, names, false, alloc.vec.Vec.new (Option (U32 × Usize))) := by
      exact ⟨fun p mem => Nat.lt_of_lt_of_le (hps p mem) (step.termLen_le hp),
        (by simp [alloc.vec.Vec.new]),
        by intro o mem; simp [alloc.vec.Vec.new] at mem⟩
    obtain ⟨openedFrame, returned⟩ := checkCtorTelescopeLoopFrame rows _ _ _ _ mid _ _ _
      (tr, cc, cap, back0, back1, back2, back3) runLoop step.1 (ckStep_envHandles hp step hh)
      (Nat.lt_of_lt_of_le hc.1 (step.termLen_le hp)) (by simp [alloc.vec.Vec.new])
      capIn (fun x => rfl)
    have total := step.trans openedFrame
    cases tr with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨total.1, total.2.1, total.2.2, fun _ _ impossible => by cases impossible⟩
    | Ok value =>
      obtain ⟨values, ty⟩ := value
      reduce_lets hcall
      obtain ⟨tyBound, shapeBound⟩ := returned values ty rfl
      obtain ⟨⟨app, after⟩, hApp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases (ind_app_frame total.1 tyBound hApp).1
      cases app with
      | none =>
        simp only [lift, bind_ok] at hcall
        iterate 7 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        cases Result.ok_injective hcall
        exact ⟨total.1, total.2.1, total.2.2, fun _ _ impossible => by cases impossible⟩
      | some found =>
        obtain ⟨idx, indices⟩ := found
        reduce_lets hcall
        obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        obtain ⟨exit, exitCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        have tail := checkCtorTailChecker inds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exitCall
        cases exit with
        | inl out =>
          obtain ⟨r0, finish⟩ := out
          obtain ⟨rfl, err, rfl⟩ := tail
          cases Result.ok_injective hcall
          exact ⟨total.1, total.2.1, total.2.2, fun _ _ impossible => by cases impossible⟩
        | inr out =>
          obtain ⟨bit, finish⟩ := out
          cases tail
          cases Result.ok_injective hcall
          refine ⟨total.1, total.2.1, total.2.2, ?_⟩
          intro refl shapes accepted
          cases accepted
          change ctorShapesIn cc (capturedShapes k3)
          rw [← shapesEq]
          exact shapeBound

private theorem checkCtorsLoopPhys (inds : Slice inductive.Ind) (params levels names : Slice U32)
    (result : U32) (fields : inductive.Fields) (rows : U32 → Option env.Decl) :
    ∀ (it : core.slice.iter.Iter inductive.Ctor) (ck : check.Checker) (reflexive : Bool)
      (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) out,
      inductive.check_ctors_loop inds params levels names it ck result fields reflexive shapes = .ok out →
      EnginePhysOK rows ck.en → EnvHandlesIn ck.en.t rows →
      (∀ c ∈ sliceRest it, CtorHandlesIn ck.en.t c) →
      (∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind) →
      (∀ p ∈ params.val, p.val < termLen ck.en.t.scope) →
      (∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels) →
      result.val < arenaLen ck.en.t.u.levels →
      (∀ sh ∈ shapes.val, ctorShapesIn ck sh) →
      CkStep rows ck out.2 ∧
        ∀ refl shapes', out.1 = .Ok (refl, shapes') →
          ∀ sh ∈ shapes'.val, ctorShapesIn out.2 sh := by
  partial_induct inductive.check_ctors_loop
  intro loop ih it ck reflexive shapes out call hp hh hctors hinds hps hls hres oldShapes
  obtain ⟨⟨next, nextIt⟩, iter, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases next with
  | none =>
    cases Result.ok_injective call
    refine ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, ?_⟩
    intro refl shapes' accepted
    cases core.result.Result.Ok.inj accepted
    exact oldShapes
  | some ctor =>
    have mem : ctor ∈ sliceRest it := List.mem_of_mem_head? head.symm
    obtain ⟨⟨r, mid⟩, check, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨phys, pre, env, bounds⟩ := check_ctor_phys_frame hp hh (hctors _ mem) hinds hps hls hres check
    have step : CkStep rows ck mid := ⟨phys, pre, env⟩
    cases r with
    | Err error =>
      obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨step, fun _ _ accepted => by cases accepted⟩
    | Ok value =>
      obtain ⟨isRefl, ctorShape⟩ := value
      reduce_lets call
      obtain ⟨reflection, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨moreShapes, pushed, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      have ⟨termLe, levelLe⟩ := terms_prefix_lens hp.terms.terms phys.terms.terms pre
      have moreBounds : ∀ sh ∈ moreShapes.val, ctorShapesIn mid sh := by
        intro sh membership
        rw [Layered.Check.vec_push_val pushed, List.mem_append, List.mem_singleton] at membership
        rcases membership with old | rfl
        · exact fun o mem e n accepted => Nat.lt_of_lt_of_le (oldShapes _ old o mem e n accepted) termLe
        · exact bounds _ _ rfl
      obtain ⟨step', finalBounds⟩ := ih nextIt mid reflection moreShapes out call phys
        (ckStep_envHandles hp step hh)
        (fun c hm => declHandlesIn_of_prefix (hctors c (sliceRest_tail_mem tail hm))
          hp.terms.terms phys.terms.terms pre)
        (fun i hm => declHandlesIn_of_prefix (hinds i hm) hp.terms.terms phys.terms.terms pre)
        (fun p hm => Nat.lt_of_lt_of_le (hps p hm) termLe)
        (fun l hm => Nat.lt_of_lt_of_le (hls l hm) levelLe) (Nat.lt_of_lt_of_le hres levelLe) moreBounds
      exact ⟨step.trans step', finalBounds⟩

/-- S4 constructor checking (`inductive.check_ctors`): iterates `check_ctor_phys_frame` across
all constructors under `fields` (`Fields.Positive` or `Fields.Restored`), returning
`(reflexive, shapes)` and preserving `EnginePhysOK`. -/
theorem check_ctors_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.check_ctors ck ctors inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ refl shapes, r = .Ok (refl, shapes) →
      ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck'.en.t.scope := by
  unfold inductive.check_ctors at hcall
  obtain ⟨it, run, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at run
  cases Result.ok_injective run
  obtain ⟨step, bounds⟩ := checkCtorsLoopPhys inds params levels names result fields rows _ ck _ _ (r, ck')
    hcall hp hh (by simpa [sliceRest] using hctors) hinds hps hls hres (by simp [alloc.vec.Vec.new])
  exact ⟨step.1, step.2.1, step.2.2, bounds⟩

/-! ### §2.2 S6: Recursor generation and computation rules -/

section

open Leap.Refinement.Fixpoint

/-- The handle bounds of one recursive-field entry `(f, j, is, xs)` of `Recursors.rule`. -/
private def RecEntryIn (N : Nat) (entry : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32) : Prop :=
  entry.1.val < N ∧ (∀ x ∈ entry.2.2.1.val, x.val < N) ∧ (∀ x ∈ entry.2.2.2.val, x.val < N)

private theorem RecEntryIn.mono {N N' : Nat} {entry : U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32}
    (h : RecEntryIn N entry) (hle : N ≤ N') : RecEntryIn N' entry :=
  ⟨by have := h.1; omega, fun x hx => by have := h.2.1 x hx; omega,
    fun x hx => by have := h.2.2 x hx; omega⟩

/-- The handle bounds of one `ctor_args` entry of `Recursors.rules`. -/
private def CaIn (N : Nat)
    (ca : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)) : Prop :=
  (∀ f ∈ ca.1.val, f.val < N) ∧ ∀ entry ∈ ca.2.val, RecEntryIn N entry

private theorem CaIn.mono {N N' : Nat}
    {ca : alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    (h : CaIn N ca) (hle : N ≤ N') : CaIn N' ca :=
  ⟨fun f hf => by have := h.1 f hf; omega, fun e he => (h.2 e he).mono hle⟩

private theorem instantiate_pis_loop_frame {rows : U32 → Option env.Decl} :
    ∀ (iter : core.slice.iter.Iter U32) (c : check.Checker) (ty : U32)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker),
      inductive.instantiate_pis_loop iter c ty = .ok out →
      EnginePhysOK rows c.en → ty.val < termLen c.en.t.scope →
      (∀ p ∈ sliceRest iter, p.val < termLen c.en.t.scope) →
      CkStep rows c out.2 ∧ ∀ ty', out.1 = .Ok ty' → ty'.val < termLen out.2.en.t.scope := by
  partial_induct inductive.instantiate_pis_loop
  intro loop ih iter c ty out h hp hty hps
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, fun _ hr => by cases hr; exact hty⟩
  | some p =>
    have hp0 : p.val < termLen c.en.t.scope :=
      hps p (List.mem_of_mem_head? ho.symm)
    reduce_lets h
    obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hs1, hr1⟩ := checker_pi_step hp hty h1
    have hle1 := hs1.termLen_le hp
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨hs1, fun _ hr => by cases hr⟩
    | Ok val =>
      obtain ⟨v, a, b⟩ := val
      obtain ⟨-, -, hb⟩ := hr1 _ _ _ rfl
      reduce_lets h
      obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
      obtain ⟨ht2, hn2, hpre2, hty1⟩ := terms_subst_phys_frame hs1.1.terms.terms hs1.1.names.tNames
        hb (by omega) hsub
      have hp2 : EnginePhysOK rows { ck1.en with t := t } :=
        ⟨hs1.1.terms.withTerms ht2 hpre2, hs1.1.names.withTerms hn2⟩
      have hs2 : CkStep rows ck1 { ck1 with en := { ck1.en with t := t } } := ⟨hp2, hpre2, rfl⟩
      have hle2 : termLen ck1.en.t.scope ≤ termLen t.scope := hs2.termLen_le hs1.1
      obtain ⟨hs3, hr3⟩ := ih _ _ _ _ h hp2 hty1 (fun q hq => by
        have := hps q (by rw [hrest] at hq; exact List.mem_of_mem_tail hq)
        exact Nat.lt_of_lt_of_le (by omega) hle2)
      exact ⟨(hs1.trans hs2).trans hs3, hr3⟩

theorem instantiate_pis_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ty : U32} {values : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hvals : ∀ p ∈ values.val, p.val < termLen ck.en.t.scope)
    (h : inductive.instantiate_pis ck ty values = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ ty', r = .Ok ty' → ty'.val < termLen ck'.en.t.scope := by
  unfold inductive.instantiate_pis at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact instantiate_pis_loop_frame _ _ _ _ h hp hty (fun p hp' => hvals p (by simpa [sliceRest] using hp'))

private theorem index_locals_loop_frame {rows : U32 → Option env.Decl} :
    ∀ (c : check.Checker) (ty : U32) (indices : alloc.vec.Vec U32) (e : env.Environment)
      (c1 : synthetic.Context)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker),
      inductive.index_locals_loop c ty indices e c1 = .ok out →
      EnginePhysOK rows c.en → ty.val < termLen c.en.t.scope →
      (∀ x ∈ indices.val, x.val < termLen c.en.t.scope) →
      CkStep rows c out.2 ∧ ∀ is, out.1 = .Ok is → ∀ x ∈ is.val, x.val < termLen out.2.en.t.scope := by
  partial_induct inductive.index_locals_loop
  intro loop ih c ty indices e c1 out h hp hty hxs
  obtain ⟨⟨r1, ck⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨hs1, hr1⟩ := checker_whnf_step hp hty h1
  have hle1 := hs1.termLen_le hp
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases r1 with
  | Err _ =>
    cases Result.ok_injective hs
    cases Result.ok_injective h
    exact ⟨hs1, fun _ hr => by cases hr⟩
  | Ok val =>
    have hval := hr1 val rfl
    obtain ⟨s1, hs1d, hs⟩ := bind_eq_ok hs
    have hss : s1 = ck.en.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1d
      exact (Result.ok_injective hs1d).symm
    subst hss
    obtain ⟨nv, hnv, hs⟩ := bind_eq_ok hs
    have hspec := view_node_spec hnv
    cases nv with
    | Pi a b =>
      obtain ⟨ha, hb⟩ := pi_children_lt hs1.1.terms.terms hval hspec
      obtain ⟨⟨a1, ck1⟩, h2, hs⟩ := bind_eq_ok hs
      obtain ⟨hp2, hpre2, henv2, ha1⟩ := unannotated_phys_frame hs1.1 ha h2
      have hs2 : CkStep rows ck ck1 := ⟨hp2, hpre2, henv2⟩
      have hle2 := hs2.termLen_le hs1.1
      obtain ⟨⟨r3, ck2⟩, h3, hs⟩ := bind_eq_ok hs
      obtain ⟨hs3, hr3⟩ := checker_checked_local_step hp2 ha1 h3
      have hle3 := hs3.termLen_le hp2
      have hs13 := (hs1.trans hs2).trans hs3
      cases r3 with
      | Err _ =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact ⟨hs13, fun _ hr => by cases hr⟩
      | Ok val1 =>
        have hv1 := hr3 val1 rfl
        obtain ⟨indices1, hpush, hs⟩ := bind_eq_ok hs
        have hpushv := vec_push_val_phys hpush
        obtain ⟨⟨ty1, t⟩, hsub, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨ht4, hn4, hpre4, hty1⟩ := terms_subst_phys_frame hs3.1.terms.terms hs3.1.names.tNames
          (by omega) hv1 hsub
        have hp4 : EnginePhysOK rows { ck2.en with t := t } :=
          ⟨hs3.1.terms.withTerms ht4 hpre4, hs3.1.names.withTerms hn4⟩
        have hs4 : CkStep rows ck2 { ck2 with en := { ck2.en with t := t } } := ⟨hp4, hpre4, rfl⟩
        have hle4 : termLen ck2.en.t.scope ≤ termLen t.scope := hs4.termLen_le hs3.1
        reduce_lets h
        obtain ⟨hs5, hr5⟩ := ih _ _ _ _ _ _ h hp4 hty1 (fun x hx => by
          rw [hpushv, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx
          · have := hxs x hx; exact Nat.lt_of_lt_of_le (by omega) hle4
          · subst hx; exact Nat.lt_of_lt_of_le hv1 hle4)
        exact ⟨(hs13.trans hs4).trans hs5, hr5⟩
    | _ =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact ⟨hs1, fun is hr x hx => by
        cases hr; have := hxs x hx; change x.val < termLen ck.en.t.scope; omega⟩

theorem index_locals_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker} {ty : U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (h : inductive.index_locals ck ty = .ok (r, ck')) :
    CkStep rows ck ck' ∧ ∀ is, r = .Ok is → ∀ x ∈ is.val, x.val < termLen ck'.en.t.scope := by
  unfold inductive.index_locals at h
  exact index_locals_loop_frame _ _ _ _ _ _ h hp hty (fun x hx => by simp [alloc.vec.Vec.new] at hx)

/-- `binder_locals` opens one local per binder, all in range, keeping the checker invariant. -/
private theorem binder_locals_loop_frame {rows : U32 → Option env.Decl} :
    ∀ (iter : core.ops.range.Range Usize) (c : check.Checker) (ty : U32) (locals : alloc.vec.Vec U32)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker),
      inductive.binder_locals_loop iter c ty locals = .ok out →
      EnginePhysOK rows c.en → ty.val < termLen c.en.t.scope →
      (∀ p ∈ locals.val, p.val < termLen c.en.t.scope) →
      CkStep rows c out.2 ∧ ∀ ps, out.1 = .Ok ps →
        ps.val.length = locals.val.length + (iter.«end».val - iter.start.val) ∧
        ∀ p ∈ ps.val, p.val < termLen out.2.en.t.scope := by
  partial_induct inductive.binder_locals_loop
  intro loop ih iter c ty locals out h hp hty hls
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · cases Result.ok_injective h
    exact ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, fun ps hps => by
      cases hps; exact ⟨by omega, hls⟩⟩
  · reduce_lets h
    obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hs1', hr1⟩ := checker_pi_step hp hty h1
    have hle1 := hs1'.termLen_le hp
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨hs1', fun _ hps => by cases hps⟩
    | Ok val =>
      obtain ⟨binder, a, b⟩ := val
      obtain ⟨hbinder, ha, hb⟩ := hr1 _ _ _ rfl
      reduce_lets h
      obtain ⟨⟨a1, ck2⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨hp2, hpre2, henv2, ha1⟩ := unannotated_phys_frame hs1'.1 ha h2
      have hs2 : CkStep rows ck1 ck2 := ⟨hp2, hpre2, henv2⟩
      have hle2 := hs2.termLen_le hs1'.1
      obtain ⟨⟨r3, ck3⟩, h3, h⟩ := bind_eq_ok h
      obtain ⟨hs3, hr3⟩ := checker_checked_local_step hp2 ha1 h3
      have hle3 := hs3.termLen_le hp2
      have hs13 := (hs1'.trans hs2).trans hs3
      cases r3 with
      | Err _ => cases Result.ok_injective h; exact ⟨hs13, fun _ hps => by cases hps⟩
      | Ok val1 =>
        have hv1 := hr3 val1 rfl
        obtain ⟨locals1, hpush, h⟩ := bind_eq_ok h
        have hpushv := vec_push_val_phys hpush
        obtain ⟨⟨ty1, t⟩, hsub, h⟩ := bind_eq_ok h
        obtain ⟨ht4, hn4, hpre4, hty1⟩ := terms_subst_phys_frame hs3.1.terms.terms hs3.1.names.tNames
          (by omega) hv1 hsub
        have hp4 : EnginePhysOK rows { ck3.en with t := t } :=
          ⟨hs3.1.terms.withTerms ht4 hpre4, hs3.1.names.withTerms hn4⟩
        have hs4 : CkStep rows ck3 { ck3 with en := { ck3.en with t := t } } := ⟨hp4, hpre4, rfl⟩
        have hle4 : termLen ck3.en.t.scope ≤ termLen t.scope := hs4.termLen_le hs3.1
        obtain ⟨hs5, hr5⟩ := ih _ _ _ _ _ h hp4 hty1 (fun p hp' => by
          rw [hpushv, List.mem_append, List.mem_singleton] at hp'
          rcases hp' with hp' | hp'
          · have := hls p hp'; exact Nat.lt_of_lt_of_le (by omega) hle4
          · subst hp'; exact Nat.lt_of_lt_of_le hv1 hle4)
        refine ⟨(hs13.trans hs4).trans hs5, fun ps hps => ?_⟩
        obtain ⟨hlen, hin⟩ := hr5 ps hps
        refine ⟨?_, hin⟩
        rw [hlen, hpushv, List.length_append, List.length_singleton, hs1, he1]
        omega

theorem InfoHandlesIn.grow {t t' : term.Terms} {info : inductive.Info} (h : InfoHandlesIn t info)
    (hle : termLen t.scope ≤ termLen t'.scope) : InfoHandlesIn t' info :=
  ⟨fun i hi => by have := h.indices i hi; omega, by have := h.major; omega, by have := h.motive; omega⟩

/-- S6.1 `binder_locals`: opens the first former's `n` parameters into the fresh generator local
context (`genP` in `GenSortOfT`, §2.7), preserving `EnginePhysOK`. -/
theorem binder_locals_phys_frame {ck ck' : check.Checker} {ty : U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.binder_locals ck ty n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ps, r = .Ok ps → ps.val.length = n.val ∧ ∀ p ∈ ps.val, p.val < termLen ck'.en.t.scope := by
  unfold inductive.binder_locals at hcall
  obtain ⟨⟨hp', hpre, henv⟩, hr⟩ := binder_locals_loop_frame (rows := rows) _ _ _ _ _ hcall hp hty
    (fun p hp => by simp [alloc.vec.Vec.new] at hp)
  exact ⟨hp', hpre, henv, fun ps hps => by
    obtain ⟨hlen, hin⟩ := hr ps hps
    exact ⟨by simpa [alloc.vec.Vec.new] using hlen, hin⟩⟩

/-- S6.2a `motive_info`: instantiates one former's parameters and opens its index locals,
building `constant(ind.d.name, levels)` (`inductive.rs:1742`), preserving `EnginePhysOK` and
yielding `InfoHandlesIn` on `.Ok`. -/
theorem motive_info_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ind : inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result inductive.Info (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hind : IndHandlesIn ck.en.t ind ∧ ind.d.«name».val < arenaLen ck.en.env.names)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.motive_info ck ind params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ info, r = .Ok info → InfoHandlesIn ck'.en.t info := by
  suffices CkStep rows ck ck' ∧ ∀ info, r = .Ok info → InfoHandlesIn ck'.en.t info from
    ⟨this.1.1, this.1.2.1, this.1.2.2, this.2⟩
  unfold inductive.motive_info at hcall
  obtain ⟨⟨r1, ck1⟩, h1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hs1, hr1⟩ := instantiate_pis_frame hp hind.1.1 hps h1
  cases r1 with
  | Err _ => cases Result.ok_injective hcall; exact ⟨hs1, fun _ hr => by cases hr⟩
  | Ok val =>
    have hval := hr1 val rfl
    obtain ⟨⟨r2, ck2⟩, h2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hs2, hr2⟩ := index_locals_frame hs1.1 hval h2
    have hs12 := hs1.trans hs2
    cases r2 with
    | Err _ => cases Result.ok_injective hcall; exact ⟨hs12, fun _ hr => by cases hr⟩
    | Ok val1 =>
      have hv1 := hr2 val1 rfl
      have hle02 := hs12.termLen_le hp
      reduce_lets hcall
      split at hcall
      · obtain ⟨e, -, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall
        exact ⟨hs12, fun _ hr => by cases hr⟩
      · have hp2 := hs12.1
        have hN : ind.d.«name».val < arenaLen ck2.en.env.names := by rw [hs12.2.2]; exact hind.2
        obtain ⟨⟨cf, t⟩, hc, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht1, hn1, hpre1, hcf⟩ := terms_constant_phys_frame hp2.terms.terms hp2.names.tNames hN hc
        obtain ⟨⟨it, t1⟩, ha1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht2, hn2, hpre2, hit⟩ := terms_apps_phys_frame ht1 hn1 ha1
        obtain ⟨⟨it1, t2⟩, ha2, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht3, hn3, hpre3, hit1⟩ := terms_apps_phys_frame ht2 hn2 ha2
        have hit1' : it1.val < termLen t2.scope := hit1 (hit hcf)
        have hsW := ckStep_withTerms hp2 ht3 hn3 (hpre1.trans (hpre2.trans hpre3))
        have hleW : termLen ck2.en.t.scope ≤ termLen t2.scope := hsW.termLen_le hp2
        obtain ⟨⟨r3, ck3⟩, h3, hcall⟩ := bind_eq_ok hcall
        obtain ⟨hs3, hr3⟩ := checker_checked_local_step hsW.1 hit1' h3
        have hs03 := (hs12.trans hsW).trans hs3
        have hle3 : termLen t2.scope ≤ termLen ck3.en.t.scope := hs3.termLen_le hsW.1
        cases r3 with
        | Err _ => cases Result.ok_injective hcall; exact ⟨hs03, fun _ hr => by cases hr⟩
        | Ok val2 =>
          have hv2 := hr3 val2 rfl
          have hp3 := hs3.1
          obtain ⟨⟨sort, t3⟩, hnode, hcall⟩ := bind_eq_ok hcall
          obtain ⟨ht4, hn4, hpre4, hsort⟩ := terms_node_phys_frame hp3.terms.terms hp3.names.tNames
            (nd := .Sort elim) trivial hnode
          have hs4 := ckStep_withTerms hp3 ht4 hn4 hpre4
          have hle4 : termLen ck3.en.t.scope ≤ termLen t3.scope := hs4.termLen_le hp3
          obtain ⟨s1, hs1v, hcall⟩ := bind_eq_ok hcall
          have hs1v' : s1.val = [val2] := by
            simp only [lift, Array.to_slice] at hs1v
            cases Result.ok_injective hs1v
            rfl
          obtain ⟨⟨mt, ck4⟩, h4, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hs5, hmt⟩ := checker_bind_step hs4.1
            (fun v hv => by rw [hs1v', List.mem_singleton] at hv; subst hv; change v.val < termLen t3.scope; omega)
            hsort h4
          have hle5 : termLen t3.scope ≤ termLen ck4.en.t.scope := hs5.termLen_le hs4.1
          obtain ⟨⟨mt1, ck5⟩, h5, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hs6, hmt1⟩ := checker_bind_step hs5.1
            (fun v hv => by have := hv1 v (by simpa [alloc.vec.Vec.deref] using hv); omega) hmt h5
          have hle6 := hs6.termLen_le hs5.1
          obtain ⟨⟨r7, ck6⟩, h7, hcall⟩ := bind_eq_ok hcall
          obtain ⟨hs7, hr7⟩ := checker_checked_local_step hs6.1 hmt1 h7
          have hle7 := hs7.termLen_le hs6.1
          have hs07 := (((hs03.trans hs4).trans hs5).trans hs6).trans hs7
          cases r7 with
          | Err _ => cases Result.ok_injective hcall; exact ⟨hs07, fun _ hr => by cases hr⟩
          | Ok val3 =>
            cases Result.ok_injective hcall
            refine ⟨hs07, fun info hinfo => ?_⟩
            cases hinfo
            exact ⟨fun i hi => by have := hv1 i hi; omega, by dsimp only; omega, hr7 val3 rfl⟩

private theorem motive_infos_loop_frame {rows : U32 → Option env.Decl} (params levels : Slice U32)
    (elim : U32) :
    ∀ (iter : core.slice.iter.Iter inductive.Ind) (ck : check.Checker) (infos : alloc.vec.Vec inductive.Info)
      (out : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) ×
        check.Checker),
      inductive.motive_infos_loop params levels iter ck elim infos = .ok out →
      EnginePhysOK rows ck.en →
      (∀ ind ∈ sliceRest iter, IndHandlesIn ck.en.t ind ∧ ind.d.«name».val < arenaLen ck.en.env.names) →
      (∀ p ∈ params.val, p.val < termLen ck.en.t.scope) →
      (∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels) → elim.val < arenaLen ck.en.t.u.levels →
      (∀ info ∈ infos.val, InfoHandlesIn ck.en.t info) →
      CkStep rows ck out.2 ∧ ∀ is, out.1 = .Ok is →
        is.val.length = infos.val.length + (sliceRest iter).length ∧
        ∀ info ∈ is.val, InfoHandlesIn out.2.en.t info := by
  partial_induct inductive.motive_infos_loop
  intro loop ih iter ck infos out h hp hinds hps hls helim hinfos
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h
    have : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    exact ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, fun is hr => by
      cases hr; exact ⟨by rw [this]; rfl, hinfos⟩⟩
  | some ind =>
    have hcons : sliceRest iter = ind :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    have hind := hinds ind (by rw [hcons]; exact List.mem_cons_self ..)
    reduce_lets h
    obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, hpre1, henv1, hr1⟩ := motive_info_phys_frame hp hind hps hls helim h1
    have hs1 : CkStep rows ck ck1 := ⟨hp1, hpre1, henv1⟩
    have hle1 := hs1.termLen_le hp
    have hlel := (terms_prefix_lens hp.terms.terms hp1.terms.terms hpre1).2
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨hs1, fun _ hr => by cases hr⟩
    | Ok info =>
      obtain ⟨infos1, hpush, h⟩ := bind_eq_ok h
      have hpushv := vec_push_val_phys hpush
      obtain ⟨hs2, hr2⟩ := ih _ _ _ _ h hp1
        (fun i hi => by
          obtain ⟨h1', h2'⟩ := hinds i (by rw [hcons]; exact List.mem_cons_of_mem _ hi)
          exact ⟨declHandlesIn_of_prefix h1' hp.terms.terms hp1.terms.terms hpre1, by rw [henv1]; exact h2'⟩)
        (fun p hp' => by have := hps p hp'; omega) (fun l hl => by have := hls l hl; omega) (by omega)
        (fun i hi => by
          rw [hpushv, List.mem_append, List.mem_singleton] at hi
          rcases hi with hi | rfl
          · exact (hinfos i hi).grow hle1
          · exact hr1 _ rfl)
      refine ⟨hs1.trans hs2, fun is hr => ?_⟩
      obtain ⟨hlen, hin⟩ := hr2 is hr
      refine ⟨?_, hin⟩
      rw [hlen, hpushv, hcons, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- S6.2 `motive_infos`: iterates `motive_info_phys_frame` across every former in `inds`. -/
theorem motive_infos_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind ∧ ind.d.«name».val < arenaLen ck.en.env.names)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.motive_infos ck inds params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ infos, r = .Ok infos →
      infos.val.length = inds.val.length ∧ ∀ info ∈ infos.val, InfoHandlesIn ck'.en.t info := by
  unfold inductive.motive_infos at hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨⟨hp', hpre, henv⟩, hr⟩ := motive_infos_loop_frame (rows := rows) params levels elim _ _ _ _ hcall hp
    (fun i hi => hinds i (by simpa [sliceRest] using hi)) hps hls helim
    (fun i hi => by simp [alloc.vec.Vec.new] at hi)
  exact ⟨hp', hpre, henv, fun is h => by
    obtain ⟨hlen, hin⟩ := hr is h
    exact ⟨by simpa [alloc.vec.Vec.new, sliceRest] using hlen, hin⟩⟩

/-- S6.3a `ctor_fields`: opens one constructor's non-parameter field telescope in `ck`,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem ctor_fields_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {params : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hc : CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.ctor_fields ck c params = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ fs ret, r = .Ok (fs, ret) →
      (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧ ret.val < termLen ck'.en.t.scope := by
  suffices CkStep rows ck ck' ∧ ∀ fs ret, r = .Ok (fs, ret) →
      (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧ ret.val < termLen ck'.en.t.scope from
    ⟨this.1.1, this.1.2.1, this.1.2.2, this.2⟩
  unfold inductive.ctor_fields at hcall
  obtain ⟨⟨r1, ck1⟩, h1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hs1, hr1⟩ := checker_telescope_loop_frame (rows := rows) _
    (fun (next : Slice U32) (ck : check.Checker) => ∀ p ∈ next.val, p.val < termLen ck.en.t.scope)
    (by
      intro next ck i dom body out hP hcl hp' hdom hbody
      simp only [inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic] at hcl
      obtain ⟨⟨r, ck1, c⟩, h1, hcl⟩ := bind_eq_ok hcl
      cases Result.ok_injective hcl
      dsimp only
      unfold inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h1
      reduce_lets h1
      obtain ⟨o, ho, h1⟩ := bind_eq_ok h1
      obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h1
      have hcp : o1 = o := by
        cases o <;> (simp only [core.option.OptionShared0T.copied] at ho1; exact (Result.ok_injective ho1).symm)
      have hgo := Layered.Check.core_slice_get_eq ho
      cases Result.ok_injective h1
      refine ⟨⟨hp', Layered.Check.TermsPrefix.refl _, rfl⟩, fun v hv => ?_, hP⟩
      cases hv
      rw [hgo] at hcp
      exact hP v (List.mem_of_getElem? hcp.symm))
    (fun next ck ck' hP hp' hs p hp'' => by have := hP p hp''; have := hs.termLen_le hp'; omega)
    _ _ _ _ _ h1 hp hc.1 (fun v hv => by simp [alloc.vec.Vec.new] at hv) hps
  have hle1 := hs1.termLen_le hp
  cases r1 with
  | Err _ => cases Result.ok_injective hcall; exact ⟨hs1, fun _ _ hr => by cases hr⟩
  | Ok val =>
    obtain ⟨ps, ty⟩ := val
    obtain ⟨-, hty⟩ := hr1 ps ty rfl
    reduce_lets hcall
    split at hcall
    · obtain ⟨e, -, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
      exact ⟨hs1, fun _ _ hr => by cases hr⟩
    · obtain ⟨hs2, hr2⟩ := checker_telescope_loop_frame (rows := rows) _ (fun _ _ => True)
        (by
          intro next ck i dom body out _ hcl hp' hdom hbody
          simp only [inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic] at hcl
          obtain ⟨⟨r0, ckr, c0⟩, h0, hcl⟩ := bind_eq_ok hcl
          cases Result.ok_injective hcl
          dsimp only
          unfold inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h0
          reduce_lets h0
          have hcl := h0
          obtain ⟨⟨a1, ck1⟩, h1, hcl⟩ := bind_eq_ok hcl
          obtain ⟨hp1, hpre1, henv1, ha1⟩ := unannotated_phys_frame hp' hdom h1
          have hs1 : CkStep rows ck ck1 := ⟨hp1, hpre1, henv1⟩
          obtain ⟨⟨r2, ck2⟩, h2, hcl⟩ := bind_eq_ok hcl
          obtain ⟨hs2, hr2⟩ := checker_checked_local_step hp1 ha1 h2
          reduce_lets hcl
          cases r2 with
          | Err _ => cases Result.ok_injective hcl; exact ⟨hs1.trans hs2, fun _ hv => (by cases hv), trivial⟩
          | Ok v =>
            cases Result.ok_injective hcl
            exact ⟨hs1.trans hs2, fun v' hv => by cases hv; exact hr2 v rfl, trivial⟩)
        (fun _ _ _ _ _ _ => trivial) _ _ _ _ _ hcall hs1.1 hty
        (fun v hv => by simp [alloc.vec.Vec.new] at hv) trivial
      exact ⟨hs1.trans hs2, hr2⟩

private theorem levelEqFrame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {a b : U32} {r : Bool} (hp : EnginePhysOK rows en)
    (call : nbe.Engine.level_eq en a b = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t ∧ en'.env = en.env := by
  unfold nbe.Engine.level_eq at call
  split at call
  · cases Result.ok_injective call
    exact ⟨hp, rfl, rfl⟩
  · simp only [lift, bind_ok] at call
    obtain ⟨cached, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases cached with
    | some answer =>
      cases Result.ok_injective call
      exact ⟨hp, rfl, rfl⟩
    | none =>
      iterate 2 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
      · exact ⟨hp.terms.terms, hp.terms.storeTerms, hp.terms.locals, hp.terms.frozen, hp.terms.failureExpr⟩
      · exact ⟨hp.names.tNames, ⟨hp.names.storeNames.lvlNames, hp.names.storeNames.valNames⟩, hp.names.envRows, hp.names.envNames, hp.names.keys,
          hp.names.known, hp.names.ctxNames, hp.names.params, hp.names.failureNames⟩

private theorem checkerIsPropStep {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (call : check.Checker.is_prop ck e = .ok (r, ck')) : CkStep rows ck ck' := by
  unfold check.Checker.is_prop at call
  obtain ⟨⟨inferred, mid⟩, infer, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨midPhys, midTerms, _⟩ := inferTermPhysFrame hp he infer
  have midEnv := congrArg NamesKey.env (engine_infer_term_keeps_key infer)
  cases inferred with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨midPhys, midTerms, midEnv⟩
  | Ok v =>
    obtain ⟨⟨_, final⟩, isSort, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases Result.ok_injective call
    unfold nbe.Engine.is_sort_zero at isSort
    obtain ⟨⟨r0, reduced⟩, whnf, isSort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok isSort
    obtain ⟨reducedPhys, reducedTerms⟩ := engine_whnf_phys_frame midPhys whnf
    have reducedEnv := congrArg NamesKey.env (engine_whnf_keeps_key whnf)
    obtain ⟨⟨r1, verdict⟩, verdictCall, isSort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok isSort
    obtain ⟨verdictPhys, verdictTerms, _⟩ := diagnostic_verdict_phys_frame reducedPhys verdictCall
    have verdictEnv := congrArg NamesKey.env (diagnostic_verdict_keeps_key verdictCall)
    have pre := midTerms.trans (reducedTerms ▸ verdictTerms)
    have same := verdictEnv.trans (reducedEnv.trans midEnv)
    cases r1 with
    | Err error => cases Result.ok_injective isSort; exact ⟨verdictPhys, pre, same⟩
    | Ok val =>
      obtain ⟨_, _, isSort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok isSort
      obtain ⟨node, _, isSort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok isSort
      cases node <;> try (cases Result.ok_injective isSort; exact ⟨verdictPhys, pre, same⟩)
      obtain ⟨⟨bit, en⟩, levelEq, isSort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok isSort
      obtain ⟨phys, terms, env⟩ := levelEqFrame verdictPhys levelEq
      reduce_lets isSort
      split at isSort <;> cases Result.ok_injective isSort <;>
        exact ⟨phys, terms.symm ▸ pre, env.trans same⟩

private def fieldCheckOut
    (out : _root_.Sum (check.Checker × Bool) ((core.result.Result Bool (error_ast.Error error.Diagnostic)) × check.Checker)) :
    check.Checker :=
  match out with
  | .inl p => p.1
  | .inr p => p.2

private theorem hasUnfixedDataFieldLoopFrame (ra : small_args.Arguments) (rows : U32 → Option env.Decl) :
    ∀ (it : alloc.vec.into_iter.IntoIter U32) (ck : check.Checker) (found : Bool) out,
      inductive.has_unfixed_data_field_loop it ck ra found = .ok out →
      EnginePhysOK rows ck.en → CkStep rows ck (fieldCheckOut out) := by
  partial_induct inductive.has_unfixed_data_field_loop
  intro loop ih it ck found out call hp
  obtain ⟨⟨next, nextIt⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases next with
  | none => cases Result.ok_injective call; exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
  | some field =>
    obtain ⟨type, ann, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨⟨r, mid⟩, isProp, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have step := checkerIsPropStep hp (annotationBound hp ann) isProp
    cases r with
    | Err error => cases Result.ok_injective call; exact step
    | Ok answer =>
      reduce_lets call
      split at call
      · exact step.trans (ih _ _ _ _ call step.1)
      · iterate 2 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        split at call <;> exact step.trans (ih _ _ _ _ call step.1)

/-- S5 elimination check (`inductive.eliminates_only_into_prop`): determines `onlyProp` (subsingleton
elimination) while preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem eliminates_only_into_prop_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {result : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.eliminates_only_into_prop ck inds ctors params result = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  unfold inductive.eliminates_only_into_prop at hcall
  obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  split at hcall
  · reduce_lets hcall
    split at hcall
    · reduce_lets hcall
      split at hcall
      · obtain ⟨ctor, head, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        unfold inductive.has_unfixed_data_field at hcall
        obtain ⟨⟨r0, mid⟩, fields, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        have mem := List.mem_of_getElem? (Layered.Terms.slice_index_usize_val head)
        obtain ⟨phys, terms, env, _⟩ := ctor_fields_phys_frame hp (hctors ctor mem) hps fields
        have step : CkStep rows ck mid := ⟨phys, terms, env⟩
        cases r0 with
        | Err error => cases Result.ok_injective hcall; exact step
        | Ok answer =>
          obtain ⟨fs, ret⟩ := answer
          obtain ⟨⟨_, args⟩, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨it, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨out, scan, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          have finish := step.trans (hasUnfixedDataFieldLoopFrame args rows it mid false out scan phys)
          cases out <;> cases Result.ok_injective hcall <;> exact finish
      · cases Result.ok_injective hcall; exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
    · cases Result.ok_injective hcall; exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
  · cases Result.ok_injective hcall; exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩


/-- The callback of `minor_premise`'s recursive-field telescope reads the opened locals or opens a new one. -/
private theorem minor_premise_closure_frame {rows : U32 → Option env.Decl}
    (next : alloc.vec.Vec U32) (ck : check.Checker) (i : Usize) (dom body : U32)
    (out : (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker) ×
      alloc.vec.Vec U32)
    (hP : ∀ p ∈ next.val, p.val < termLen ck.en.t.scope)
    (hcl : inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      next (ck, i, dom, body) >>= (fun (x0, x1, x2) => Result.ok ((x0, x1), x2)) = .ok out)
    (hp : EnginePhysOK rows ck.en) (hdom : dom.val < termLen ck.en.t.scope) :
    CkStep rows ck out.1.2 ∧ (∀ v, out.1.1 = .Ok (some v) → v.val < termLen out.1.2.en.t.scope) ∧
      ∀ p ∈ out.2.val, p.val < termLen out.1.2.en.t.scope := by
  obtain ⟨⟨r, ck1, c⟩, h1, hcl⟩ := bind_eq_ok hcl
  cases Result.ok_injective hcl
  dsimp only
  unfold inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at h1
  reduce_lets h1
  split at h1
  · obtain ⟨val, hval, h1⟩ := bind_eq_ok h1
    cases Result.ok_injective h1
    refine ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, fun v hv => ?_, hP⟩
    cases hv
    exact hP _ (List.mem_of_getElem? (Layered.Nbe.vec_index hval))
  · obtain ⟨⟨a1, ck2⟩, h2, h1⟩ := bind_eq_ok h1
    obtain ⟨hp2, hpre2, henv2, ha1⟩ := unannotated_phys_frame hp hdom h2
    have hs2 : CkStep rows ck ck2 := ⟨hp2, hpre2, henv2⟩
    obtain ⟨⟨r3, ck3⟩, h3, h1⟩ := bind_eq_ok h1
    obtain ⟨hs3, hr3⟩ := checker_checked_local_step hp2 ha1 h3
    have hle := (hs2.trans hs3).termLen_le hp
    cases r3 with
    | Err _ =>
      cases Result.ok_injective h1
      exact ⟨hs2.trans hs3, fun _ hv => (by cases hv), fun p hp' => by have := hP p hp'; omega⟩
    | Ok v =>
      cases Result.ok_injective h1
      exact ⟨hs2.trans hs3, fun v' hv => by cases hv; exact hr3 v rfl,
        fun p hp' => by have := hP p hp'; omega⟩

/-- What `minor_premise_loop` returns: a refusal, or the minor premise with the recursive fields. -/
private def MinorLoopPost (rows : U32 → Option env.Decl) (c : check.Checker) :
    _root_.Sum ((core.result.Result (U32 × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)) ×
      check.Checker) (U32 × alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32) × check.Checker) →
    Prop
  | .inl (r, ck') => CkStep rows c ck' ∧ ∀ x, r ≠ .Ok x
  | .inr (v, rec, ck') => CkStep rows c ck' ∧ v.val < termLen ck'.en.t.scope ∧
      ∀ en ∈ rec.val, RecEntryIn (termLen ck'.en.t.scope) en

set_option maxHeartbeats 1000000 in
private theorem minor_premise_loop_frame {rows : U32 → Option env.Decl}
    (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ (c : check.Checker) (c1 : inductive.Ctor) (fields : alloc.vec.Vec U32) (ret : U32) (idx : Usize)
      (is : alloc.vec.Vec U32) (cf cv cv1 mt mt1 : U32) (ihs : alloc.vec.Vec U32)
      (recursive : alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (opened : alloc.vec.Vec U32) (s : Slice U32)
      (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter (Option (U32 × Usize))))
      (i : U32) (s1 : Str) (s2 : Slice scope_backend.PackedNode) (s3 : Slice (Std.Array U32 2#usize))
      (s4 : Slice env.DeclMeta) (e : env.Environment) (c2 : synthetic.Context)
      (s5 : Slice scope_backend.PackedNode) (s6 : Slice (Std.Array U32 2#usize)) (s7 : Slice env.DeclMeta)
      (e1 : env.Environment) (c3 : synthetic.Context) out,
      inductive.minor_premise_loop inds params levels motives c c1 fields ret idx is cf cv cv1 mt mt1 ihs
        recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3 = .ok out →
      EnginePhysOK rows c.en →
      (∀ m ∈ motives.val, m.val < termLen c.en.t.scope) → mt1.val < termLen c.en.t.scope →
      (∀ x ∈ ihs.val, x.val < termLen c.en.t.scope) → (∀ x ∈ fields.val, x.val < termLen c.en.t.scope) →
      (∀ x ∈ opened.val, x.val < termLen c.en.t.scope) →
      (∀ en ∈ recursive.val, RecEntryIn (termLen c.en.t.scope) en) →
      (∀ f ∈ sliceRest iter.fst, f.val < termLen c.en.t.scope) →
      (∀ o ∈ sliceRest iter.snd, ∀ x n, o = some (x, n) → x.val < termLen c.en.t.scope) →
      MinorLoopPost rows c out := by
  partial_induct inductive.minor_premise_loop
  intro loop ih c c1 fields ret idx is cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6
    s7 e1 c3 out h hp hmot hmt1 hihs hfields hopened hrec hfst hsnd
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨s8, hs8, h⟩ := bind_eq_ok h
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨f, shape, rfl, hfst1, hsnd1⟩
  · -- the fields are exhausted: bind the hypotheses and the fields, open the minor premise
    obtain ⟨⟨mt2, ck⟩, hb1, hs8⟩ := bind_eq_ok hs8
    obtain ⟨hsb1, hmt2⟩ := checker_bind_step hp (fun v hv => hihs v (by simpa [alloc.vec.Vec.deref] using hv)) hmt1 hb1
    have hle1 := hsb1.termLen_le hp
    obtain ⟨⟨mt3, ck1⟩, hb2, hs8⟩ := bind_eq_ok hs8
    obtain ⟨hsb2, hmt3⟩ := checker_bind_step hsb1.1
      (fun v hv => by have := hfields v (by simpa [alloc.vec.Vec.deref] using hv); omega) hmt2 hb2
    have hle2 := hsb2.termLen_le hsb1.1
    obtain ⟨⟨r, ck2⟩, hcl, hs8⟩ := bind_eq_ok hs8
    obtain ⟨hs3, hr3⟩ := checker_checked_local_step hsb2.1 hmt3 hcl
    have hle3 := hs3.termLen_le hsb2.1
    have hs13 := (hsb1.trans hsb2).trans hs3
    cases r with
    | Err _ =>
      cases Result.ok_injective hs8
      cases Result.ok_injective h
      exact ⟨hs13, fun _ hr => by cases hr⟩
    | Ok val =>
      cases Result.ok_injective hs8
      cases Result.ok_injective h
      exact ⟨hs13, hr3 val rfl, fun en hen => (hrec en hen).mono (by omega)⟩
  · have hf : f.val < termLen c.en.t.scope := hfst f (by rw [hfst1]; exact List.mem_cons_self ..)
    have hfst' : ∀ f' ∈ sliceRest iter1.fst, f'.val < termLen c.en.t.scope :=
      fun f' hf' => hfst f' (by rw [hfst1]; exact List.mem_cons_of_mem _ hf')
    have hshape : ∀ x n, shape = some (x, n) → x.val < termLen c.en.t.scope :=
      hsnd shape (by rw [hsnd1]; exact List.mem_cons_self ..)
    have hsnd' : ∀ o ∈ sliceRest iter1.snd, ∀ x n, o = some (x, n) → x.val < termLen c.en.t.scope :=
      fun o ho => hsnd o (by rw [hsnd1]; exact List.mem_cons_of_mem _ ho)
    reduce_lets hs8
    obtain ⟨s9, hs9, hs8'⟩ := bind_eq_ok hs8
    -- the step: `inl` continues the walk at a checker step with the invariant, `inr` refuses
    have step : match s9 with
        | .inl (ck', ihs', rec', iter', f') => CkStep rows c ck' ∧ iter' = iter1 ∧ f' = f ∧
            (∀ x ∈ ihs'.val, x.val < termLen ck'.en.t.scope) ∧
            (∀ en ∈ rec'.val, RecEntryIn (termLen ck'.en.t.scope) en)
        | .inr (r, ck') => CkStep rows c ck' ∧ ∀ x, r ≠ .Ok x := by
      cases shape with
      | none =>
        cases Result.ok_injective hs9
        exact ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, rfl, rfl, hihs, hrec⟩
      | some p1 =>
        obtain ⟨shape1, nargs⟩ := p1
        have hsh1 := hshape shape1 nargs rfl
        reduce_lets hs9
        obtain ⟨⟨r, ck⟩, htel, hs9⟩ := bind_eq_ok hs9
        obtain ⟨hst, hrt⟩ := checker_telescope_loop_frame (rows := rows) _
          (fun (next : alloc.vec.Vec U32) (ck : check.Checker) => ∀ p ∈ next.val, p.val < termLen ck.en.t.scope)
          (fun next ck i dom body out hP hcl hp' hdom _ => minor_premise_closure_frame next ck i dom body out hP
            hcl hp' hdom)
          (fun next ck ck' hP hp' hs p hp'' => by have := hP p hp''; have := hs.termLen_le hp'; omega)
          _ _ _ _ _ htel hp hsh1 (fun v hv => by simp [alloc.vec.Vec.new] at hv) hopened
        dsimp only at hst hrt
        have hlet := hst.termLen_le hp
        obtain ⟨s10, hs10, hs9⟩ := bind_eq_ok hs9
        have step10 : match s10 with
            | .inl (r, ck') => CkStep rows c ck' ∧ ∀ x, r ≠ .Ok x
            | .inr (ck', ihs', rec', iter', f') => CkStep rows c ck' ∧ iter' = iter1 ∧ f' = f ∧
                (∀ x ∈ ihs'.val, x.val < termLen ck'.en.t.scope) ∧
                (∀ en ∈ rec'.val, RecEntryIn (termLen ck'.en.t.scope) en) := by
          cases r with
          | Err _ => cases Result.ok_injective hs10; exact ⟨hst, fun _ hr => by cases hr⟩
          | Ok val =>
            obtain ⟨values, family⟩ := val
            obtain ⟨hvals, hfam⟩ := hrt values family rfl
            reduce_lets hs10
            obtain ⟨i3, -, hs10⟩ := bind_eq_ok hs10
            obtain ⟨s11, hs11, hs10⟩ := bind_eq_ok hs10
            have step11 : match s11 with
                | .inl (r, ck') => CkStep rows c ck' ∧ ∀ x, r ≠ .Ok x
                | .inr (ck', ihs', rec', iter', f') => CkStep rows c ck' ∧ iter' = iter1 ∧ f' = f ∧
                    (∀ x ∈ ihs'.val, x.val < termLen ck'.en.t.scope) ∧
                    (∀ en ∈ rec'.val, RecEntryIn (termLen ck'.en.t.scope) en) := by
              reduce_lets hs11
              split at hs11
              · obtain ⟨e2, -, hs11⟩ := bind_eq_ok hs11
                cases Result.ok_injective hs11
                exact ⟨hst, fun _ hr => by cases hr⟩
              · obtain ⟨s12, hs12, hs11⟩ := bind_eq_ok hs11
                have hs12v := Layered.Check.vec_index_from hs12
                obtain ⟨xs, hxs, hs11⟩ := bind_eq_ok hs11
                have hxsv : xs.val = s12.val := by
                  have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s12 (fun _ _ => rfl)
                  rw [hxs, WP.spec_ok] at hsp
                  exact (congrArg Slice.val hsp).symm
                have hxsb : ∀ x ∈ xs.val, x.val < termLen ck.en.t.scope := fun x hx => by
                  rw [hxsv, hs12v.1] at hx; exact hvals x (List.mem_of_mem_drop hx)
                obtain ⟨⟨o1, ck1⟩, hia, hs11⟩ := bind_eq_ok hs11
                obtain ⟨hck1, hidx⟩ := ind_app_frame hst.1 hfam hia
                subst ck1
                obtain ⟨r1, hr1, hs11⟩ := bind_eq_ok hs11
                obtain ⟨s13, hs13, hs11⟩ := bind_eq_ok hs11
                have step13 : match s13 with
                    | .inl (r, ck') => CkStep rows c ck' ∧ ∀ x, r ≠ .Ok x
                    | .inr (ck', ihs', rec', iter', f') => CkStep rows c ck' ∧ iter' = iter1 ∧ f' = f ∧
                        (∀ x ∈ ihs'.val, x.val < termLen ck'.en.t.scope) ∧
                        (∀ en ∈ rec'.val, RecEntryIn (termLen ck'.en.t.scope) en) := by
                  cases o1 with
                  | none =>
                    simp only [core.option.Option.ok_or] at hr1
                    cases Result.ok_injective hr1
                    obtain ⟨e3, -, hs13⟩ := bind_eq_ok hs13
                    cases Result.ok_injective hs13
                    exact ⟨hst, fun _ hr => by cases hr⟩
                  | some val1 =>
                    simp only [core.option.Option.ok_or] at hr1
                    cases Result.ok_injective hr1
                    obtain ⟨idx1, is1⟩ := val1
                    have his1 := hidx idx1 is1 rfl
                    reduce_lets hs13
                    obtain ⟨i5, hi5, hs13⟩ := bind_eq_ok hs13
                    have hi5b : i5.val < termLen ck.en.t.scope := by
                      have := hmot i5 (slice_index_mem_fact c.en.t hi5); omega
                    have ht := hst.1.terms.terms
                    have hn := hst.1.names.tNames
                    obtain ⟨⟨m, t⟩, ha1, hs13⟩ := bind_eq_ok hs13
                    obtain ⟨ht1, hn1, hpre1, hm⟩ := terms_apps_phys_frame ht hn ha1
                    obtain ⟨⟨fx, t1⟩, ha2, hs13⟩ := bind_eq_ok hs13
                    obtain ⟨ht2, hn2, hpre2, -⟩ := terms_apps_phys_frame ht1 hn1 ha2
                    obtain ⟨⟨it, t2⟩, ha3, hs13⟩ := bind_eq_ok hs13
                    obtain ⟨ht3, hn3, hpre3, hit⟩ := terms_app_phys_frame ht2 hn2 ha3
                    have hsW := ckStep_withTerms hst.1 ht3 hn3 (hpre1.trans (hpre2.trans hpre3))
                    have hleW : termLen ck.en.t.scope ≤ termLen t2.scope := hsW.termLen_le hst.1
                    obtain ⟨⟨it1, ck2⟩, hb, hs13⟩ := bind_eq_ok hs13
                    obtain ⟨hsb, hit1⟩ := checker_bind_step hsW.1
                      (fun v hv => by
                        have := hxsb v (by simpa [alloc.vec.Vec.deref] using hv)
                        change v.val < termLen t2.scope; omega) hit hb
                    have hleb : termLen t2.scope ≤ termLen ck2.en.t.scope := hsb.termLen_le hsW.1
                    obtain ⟨⟨r2, ck3⟩, hcl, hs13⟩ := bind_eq_ok hs13
                    obtain ⟨hs3, hr3⟩ := checker_checked_local_step hsb.1 hit1 hcl
                    have hle3 := hs3.termLen_le hsb.1
                    have hsall := ((hst.trans hsW).trans hsb).trans hs3
                    cases r2 with
                    | Err _ => cases Result.ok_injective hs13; exact ⟨hsall, fun _ hr => by cases hr⟩
                    | Ok val2 =>
                      obtain ⟨ihs1, hpush1, hs13⟩ := bind_eq_ok hs13
                      obtain ⟨rec1, hpush2, hs13⟩ := bind_eq_ok hs13
                      cases Result.ok_injective hs13
                      have hp1v := vec_push_val_phys hpush1
                      have hp2v := vec_push_val_phys hpush2
                      refine ⟨hsall, rfl, rfl, fun x hx => ?_, fun en hen => ?_⟩
                      · rw [hp1v, List.mem_append, List.mem_singleton] at hx
                        rcases hx with hx | hx
                        · have := hihs x hx; omega
                        · subst hx; exact hr3 _ rfl
                      · rw [hp2v, List.mem_append, List.mem_singleton] at hen
                        rcases hen with hen | hen
                        · exact (hrec en hen).mono (by omega)
                        · subst hen
                          exact ⟨by change f.val < _; omega, fun x hx => by have := his1 x hx; omega,
                            fun x hx => by have := hxsb x hx; omega⟩
                cases s13 with
                | inl p => cases Result.ok_injective hs11; exact step13
                | inr p => cases Result.ok_injective hs11; exact step13
            cases s11 with
            | inl p => cases Result.ok_injective hs10; exact step11
            | inr p => cases Result.ok_injective hs10; exact step11
        cases s10 with
        | inl p => cases Result.ok_injective hs9; exact step10
        | inr p => cases Result.ok_injective hs9; exact step10
    cases s9 with
    | inr p1 =>
      reduce_lets hs8'
      cases Result.ok_injective hs8'
      reduce_lets h
      cases Result.ok_injective h
      obtain ⟨r, ck'⟩ := p1
      exact step
    | inl t =>
      obtain ⟨ck', ihs', rec', iter', f'⟩ := t
      obtain ⟨hs', rfl, rfl, hihs', hrec'⟩ := step
      reduce_lets hs8'
      obtain ⟨opened1, hpush, hs8'⟩ := bind_eq_ok hs8'
      cases Result.ok_injective hs8'
      have hpv := vec_push_val_phys hpush
      have hle' := hs'.termLen_le hp
      reduce_lets h
      have hpost := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hs'.1
        (fun m hm => by have := hmot m hm; omega) (by omega) hihs'
        (fun x hx => by have := hfields x hx; omega)
        (fun x hx => by
          rw [hpv, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have := hopened x hx; omega
          · omega) hrec' (fun f' hf' => by have := hfst' f' hf'; omega)
        (fun o ho x n hxn => by have := hsnd' o ho x n hxn; omega)
      cases out with
      | inl p => obtain ⟨r, ck''⟩ := p; exact ⟨hs'.trans hpost.1, hpost.2⟩
      | inr p => obtain ⟨v, rec'', ck''⟩ := p; exact ⟨hs'.trans hpost.1, hpost.2⟩

/-- S6.3b `minor_premise`: chains `ctor_fields_phys_frame`, `constant(c.d.name, levels)`
(`inductive.rs:1789`), and `ck.telescope(shape, ...)` (`:1801`) for one constructor, preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem minor_premise_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {shapes : Slice (Option (U32 × Usize))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hc : CtorHandlesIn ck.en.t c ∧ c.d.«name».val < arenaLen ck.en.env.names)
    (hsh : ∀ o ∈ shapes.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (hcall : inductive.minor_premise ck c shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ m fs recArgs, r = .Ok (m, fs, recArgs) →
      m.val < termLen ck'.en.t.scope ∧
      (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧
      ∀ entry ∈ recArgs.val, entry.1.val < termLen ck'.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck'.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck'.en.t.scope) := by
  suffices CkStep rows ck ck' ∧ ∀ m fs recArgs, r = .Ok (m, fs, recArgs) →
      m.val < termLen ck'.en.t.scope ∧ (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧
      ∀ entry ∈ recArgs.val, RecEntryIn (termLen ck'.en.t.scope) entry from
    ⟨this.1.1, this.1.2.1, this.1.2.2, fun m fs ra h => let ⟨a, b, c⟩ := this.2 m fs ra h; ⟨a, b, c⟩⟩
  unfold inductive.minor_premise at hcall
  obtain ⟨⟨r1, ck1⟩, h1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp1, hpre1, henv1, hr1⟩ := ctor_fields_phys_frame hp hc.1 hps h1
  have hs1 : CkStep rows ck ck1 := ⟨hp1, hpre1, henv1⟩
  have hle1 := hs1.termLen_le hp
  have hlel1 := (terms_prefix_lens hp.terms.terms hp1.terms.terms hpre1).2
  cases r1 with
  | Err _ => cases Result.ok_injective hcall; exact ⟨hs1, fun _ _ _ hr => by cases hr⟩
  | Ok val =>
    obtain ⟨fields, ret⟩ := val
    obtain ⟨hfs, hret⟩ := hr1 fields ret rfl
    reduce_lets hcall
    split at hcall
    · obtain ⟨e, -, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
      exact ⟨hs1, fun _ _ _ hr => by cases hr⟩
    · obtain ⟨⟨o, ck2⟩, hia, hcall⟩ := bind_eq_ok hcall
      obtain ⟨hck2, hidx⟩ := ind_app_frame hp1 hret hia
      subst ck2
      obtain ⟨r2, hr2, hcall⟩ := bind_eq_ok hcall
      cases o with
      | none =>
        simp only [core.option.Option.ok_or] at hr2
        cases Result.ok_injective hr2
        obtain ⟨e1, -, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall
        exact ⟨hs1, fun _ _ _ hr => by cases hr⟩
      | some val1 =>
        simp only [core.option.Option.ok_or] at hr2
        cases Result.ok_injective hr2
        obtain ⟨idx, is⟩ := val1
        have his := hidx idx is rfl
        reduce_lets hcall
        have ht := hp1.terms.terms
        have hn := hp1.names.tNames
        have hN : c.d.«name».val < arenaLen ck1.en.env.names := by rw [henv1]; exact hc.2
        obtain ⟨⟨cf, t⟩, hcst, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht1, hn1, hpre1', hcf⟩ := terms_constant_phys_frame ht hn hN hcst
        obtain ⟨⟨cv, t1⟩, ha1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht2, hn2, hpre2, hcv⟩ := terms_apps_phys_frame ht1 hn1 ha1
        obtain ⟨⟨cv1, t2⟩, ha2, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht3, hn3, hpre3, hcv1⟩ := terms_apps_phys_frame ht2 hn2 ha2
        obtain ⟨i2, hi2, hcall⟩ := bind_eq_ok hcall
        have hi2b : i2.val < termLen ck.en.t.scope := hmot i2 (slice_index_mem_fact ck.en.t hi2)
        obtain ⟨⟨mt, t3⟩, ha3, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht4, hn4, hpre4, hmt⟩ := terms_apps_phys_frame ht3 hn3 ha3
        obtain ⟨⟨mt1, t4⟩, ha4, hcall⟩ := bind_eq_ok hcall
        obtain ⟨ht5, hn5, hpre5, hmt1⟩ := terms_app_phys_frame ht4 hn4 ha4
        have hpre15 : TermsPrefix ck1.en.t t4 := hpre1'.trans (hpre2.trans (hpre3.trans (hpre4.trans hpre5)))
        have hsW := ckStep_withTerms hp1 ht5 hn5 hpre15
        have hleW : termLen ck1.en.t.scope ≤ termLen t4.scope := hsW.termLen_le hp1
        obtain ⟨opened, hop, hcall⟩ := bind_eq_ok hcall
        have hopv : opened.val = params.val := by
          have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 params (fun _ _ => rfl)
          rw [hop, WP.spec_ok] at hsp
          exact (congrArg Slice.val hsp).symm
        obtain ⟨i3, hi3, hcall⟩ := bind_eq_ok hcall
        obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
        unfold core.slice.Slice.iter at hi3
        cases Result.ok_injective hi3
        simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
          core.iter.traits.iterator.Iterator.zip.default,
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
        cases Result.ok_injective hiter
        obtain ⟨s3, hloop, hcall⟩ := bind_eq_ok hcall
        have hpost := minor_premise_loop_frame (rows := rows) inds params levels motives _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop hsW.1
          (fun m hm => by have := hmot m hm; change m.val < termLen t4.scope; omega)
          (by change mt1.val < termLen t4.scope; exact hmt1)
          (fun x hx => by simp [alloc.vec.Vec.new] at hx)
          (fun x hx => by have := hfs x hx; change x.val < termLen t4.scope; omega)
          (fun x hx => by rw [hopv] at hx; have := hps x hx; change x.val < termLen t4.scope; omega)
          (fun en hen => by simp [alloc.vec.Vec.new] at hen)
          (fun f hf => by have := hfs f (by simpa [sliceRest, alloc.vec.Vec.deref] using hf)
                          change f.val < termLen t4.scope; omega)
          (fun o ho x n hxn => by
            have := hsh o (by simpa [sliceRest] using ho) x n hxn
            change x.val < termLen t4.scope; omega)
        cases s3 with
        | inl p =>
          obtain ⟨r', ck''⟩ := p
          reduce_lets hcall
          cases Result.ok_injective hcall
          exact ⟨(hs1.trans hsW).trans hpost.1, fun _ _ _ hr => absurd hr (hpost.2 _)⟩
        | inr t5 =>
          obtain ⟨i4, v, ck3⟩ := t5
          reduce_lets hcall
          cases Result.ok_injective hcall
          obtain ⟨hs3, hi4, hv⟩ := hpost
          have hle3 : termLen t4.scope ≤ _ := hs3.termLen_le hsW.1
          exact ⟨(hs1.trans hsW).trans hs3, fun m fs ra hr => by
            cases hr
            exact ⟨hi4, fun f hf => by have := hfs f hf; omega, hv⟩⟩

private theorem minor_premises_loop_frame {rows : U32 → Option env.Decl}
    (inds : Slice inductive.Ind) (params levels motives : Slice U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
        (core.slice.iter.Iter (alloc.vec.Vec (Option (U32 × Usize)))))
      (ck : check.Checker) (minors : alloc.vec.Vec U32)
      (cargs : alloc.vec.Vec (alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))) out,
      inductive.minor_premises_loop inds params levels motives iter ck minors cargs = .ok out →
      EnginePhysOK rows ck.en →
      (∀ c ∈ sliceRest iter.fst, CtorHandlesIn ck.en.t c ∧ c.d.«name».val < arenaLen ck.en.env.names) →
      (∀ sh ∈ sliceRest iter.snd, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope) →
      (∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind) →
      (∀ p ∈ params.val, p.val < termLen ck.en.t.scope) →
      (∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels) →
      (∀ m ∈ motives.val, m.val < termLen ck.en.t.scope) →
      (∀ m ∈ minors.val, m.val < termLen ck.en.t.scope) →
      (∀ ca ∈ cargs.val, CaIn (termLen ck.en.t.scope) ca) →
      minors.val.length = cargs.val.length →
      CkStep rows ck out.2 ∧ ∀ ms cas, out.1 = .Ok (ms, cas) →
        ms.val.length = minors.val.length + ((sliceRest iter.fst).zip (sliceRest iter.snd)).length ∧
        cas.val.length = ms.val.length ∧
        (∀ m ∈ ms.val, m.val < termLen out.2.en.t.scope) ∧
        ∀ ca ∈ cas.val, CaIn (termLen out.2.en.t.scope) ca := by
  partial_induct inductive.minor_premises_loop
  intro loop ih iter ck minors cargs out h hp hcs hshs hinds hps hls hmot hms hcas hlen
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases zip_slice_next hnext with ⟨rfl, hnil⟩ | ⟨c, sh, rfl, hfst, hsnd⟩
  · cases Result.ok_injective h
    refine ⟨⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩, fun ms cas hr => ?_⟩
    cases hr
    refine ⟨?_, hlen.symm, hms, hcas⟩
    rcases hnil with h0 | h0 <;> simp [h0]
  · have hc := hcs c (by rw [hfst]; exact List.mem_cons_self ..)
    have hsh := hshs sh (by rw [hsnd]; exact List.mem_cons_self ..)
    reduce_lets h
    obtain ⟨⟨r1, ck1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, hpre1, henv1, hr1⟩ := minor_premise_phys_frame hp hc
      (fun o ho => hsh o (by simpa [alloc.vec.Vec.deref] using ho)) hinds hps hls hmot h1
    have hs1 : CkStep rows ck ck1 := ⟨hp1, hpre1, henv1⟩
    have hle1 := hs1.termLen_le hp
    have hlel1 := (terms_prefix_lens hp.terms.terms hp1.terms.terms hpre1).2
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨hs1, fun _ _ hr => by cases hr⟩
    | Ok val =>
      obtain ⟨minor, fields, recursive⟩ := val
      obtain ⟨hmin, hfsb, hrecb⟩ := hr1 _ _ _ rfl
      reduce_lets h
      obtain ⟨minors1, hpm, h⟩ := bind_eq_ok h
      obtain ⟨cargs1, hpc, h⟩ := bind_eq_ok h
      have hpmv := vec_push_val_phys hpm
      have hpcv := vec_push_val_phys hpc
      obtain ⟨hs2, hr2⟩ := ih _ _ _ _ _ h hp1
        (fun c' hc' => by
          obtain ⟨h1', h2'⟩ := hcs c' (by rw [hfst]; exact List.mem_cons_of_mem _ hc')
          exact ⟨declHandlesIn_of_prefix h1' hp.terms.terms hp1.terms.terms hpre1, by rw [henv1]; exact h2'⟩)
        (fun sh' hsh' o ho e n hon => by
          have := hshs sh' (by rw [hsnd]; exact List.mem_cons_of_mem _ hsh') o ho e n hon; omega)
        (fun ind hind => declHandlesIn_of_prefix (hinds ind hind) hp.terms.terms hp1.terms.terms hpre1)
        (fun p hp' => by have := hps p hp'; omega) (fun l hl => by have := hls l hl; omega)
        (fun m hm => by have := hmot m hm; omega)
        (fun m hm => by
          rw [hpmv, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have := hms m hm; omega
          · exact hmin)
        (fun ca hca => by
          rw [hpcv, List.mem_append, List.mem_singleton] at hca
          rcases hca with hca | rfl
          · exact (hcas ca hca).mono hle1
          · exact ⟨hfsb, hrecb⟩)
        (by simp [hpmv, hpcv, hlen])
      refine ⟨hs1.trans hs2, fun ms cas hr => ?_⟩
      obtain ⟨hl1, hl2, hl3, hl4⟩ := hr2 ms cas hr
      refine ⟨?_, hl2, hl3, hl4⟩
      rw [hl1, hpmv, hfst, hsnd, List.length_append, List.length_singleton, List.zip_cons_cons,
        List.length_cons]
      omega

/-- S6.3 `minor_premises`: iterates `minor_premise_phys_frame` over each constructor–shape pair. -/
theorem minor_premises_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result
      (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c ∧ c.d.«name».val < arenaLen ck.en.env.names)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (hcall : inductive.minor_premises ck ctors shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ms cargs, r = .Ok (ms, cargs) →
      ms.val.length = (ctors.val.zip shapes.val).length ∧ cargs.val.length = ms.val.length ∧
      (∀ m ∈ ms.val, m.val < termLen ck'.en.t.scope) ∧
      ∀ ca ∈ cargs.val,
        (∀ f ∈ ca.1.val, f.val < termLen ck'.en.t.scope) ∧
        ∀ entry ∈ ca.2.val, entry.1.val < termLen ck'.en.t.scope ∧
          (∀ x ∈ entry.2.2.1.val, x.val < termLen ck'.en.t.scope) ∧
          (∀ x ∈ entry.2.2.2.val, x.val < termLen ck'.en.t.scope) := by
  unfold inductive.minor_premises at hcall
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨⟨hp', hpre, henv⟩, hr⟩ := minor_premises_loop_frame (rows := rows) inds params levels motives
    _ _ _ _ _ hcall hp (fun c hc => hctors c (by simpa [sliceRest] using hc))
    (fun sh hsh' => hsh sh (by simpa [sliceRest] using hsh')) hinds hps hls hmot
    (fun m hm => by simp [alloc.vec.Vec.new] at hm) (fun ca hca => by simp [alloc.vec.Vec.new] at hca) rfl
  refine ⟨hp', hpre, henv, fun ms cas h => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hr ms cas h
  exact ⟨by simpa [alloc.vec.Vec.new, sliceRest] using h1, h2, h3, fun ca hca => h4 ca hca⟩

private theorem RecursorsWF.grow {t t' : term.Terms} {N : Nat} {recs : inductive.Recursors}
    (h : RecursorsWF t N recs) (ht : TermsPhysOK t) (ht' : TermsPhysOK t') (hpre : TermsPrefix t t') :
    RecursorsWF t' N recs := by
  obtain ⟨hl, hu⟩ := terms_prefix_lens ht ht' hpre
  exact ⟨h.names, h.universes, fun l hl' => by have := h.levels l hl'; omega,
    fun p hp => by have := h.params p hp; omega, fun m hm => by have := h.motives m hm; omega,
    fun m hm => by have := h.minors m hm; omega⟩

/-- A checker whose engine terms are replaced by a sound, name-bounded prefix extension keeps
`EnginePhysOK`. -/
private theorem enginePhysOK_withTerms {rows : U32 → Option env.Decl} {en : nbe.Engine} {t' : term.Terms}
    (hp : EnginePhysOK rows en) (ht' : TermsPhysOK t') (hn' : TermNamesIn t' en.env.names)
    (hpre : TermsPrefix en.t t') : EnginePhysOK rows { en with t := t' } :=
  ⟨hp.terms.withTerms ht' hpre, hp.names.withTerms hn'⟩

private theorem rule_loop_frame {rows : U32 → Option env.Decl} (self : inductive.Recursors) :
    ∀ (iter : core.slice.iter.Iter (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (ck : check.Checker) (ihs : alloc.vec.Vec U32) (out : check.Checker × alloc.vec.Vec U32),
      inductive.Recursors.rule_loop self iter ck ihs = .ok out →
      EnginePhysOK rows ck.en → RecursorsWF ck.en.t (arenaLen ck.en.env.names) self →
      (∀ e ∈ iter.slice.val.drop iter.i, RecEntryIn (termLen ck.en.t.scope) e) →
      (∀ x ∈ ihs.val, x.val < termLen ck.en.t.scope) →
      EnginePhysOK rows out.1.en ∧ TermsPrefix ck.en.t out.1.en.t ∧ out.1.en.env = ck.en.env ∧
        ∀ x ∈ out.2.val, x.val < termLen out.1.en.t.scope := by
  partial_induct inductive.Recursors.rule_loop
  intro loop ih iter ck ihs out h hp hrecs hents hihs
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hi
    cases Result.ok_injective hnext
    try dsimp only at h
    have hlt : iter.i < iter.slice.val.length := by simpa using hi
    have hdrop := List.drop_eq_getElem_cons hlt
    have hmem : iter.slice[iter.i] ∈ iter.slice.val.drop iter.i := by
      rw [hdrop]
      first
        | exact List.mem_cons_self ..
        | (simp only [Slice.getElem_Nat_eq]; exact List.mem_cons_self ..)
        | simp [Slice.getElem_Nat_eq]
    have hent := hents _ hmem
    have hrest : ∀ e ∈ iter.slice.val.drop (iter.i + 1), RecEntryIn (termLen ck.en.t.scope) e :=
      fun e he => hents e (by rw [hdrop]; exact List.mem_cons_of_mem _ he)
    generalize iter.slice[iter.i] = entry at h hent
    obtain ⟨f, j, is, xs⟩ := entry
    obtain ⟨hf, his, hxs⟩ := hent
    have hxs' : ∀ x ∈ (alloc.vec.Vec.deref xs).val, x.val < termLen ck.en.t.scope :=
      fun x hx => hxs x (by simpa [alloc.vec.Vec.deref] using hx)
    try dsimp only at h
    have ht := hp.terms.terms
    have hn := hp.names.tNames
    obtain ⟨i, hidx, h⟩ := bind_eq_ok h
    have hiN : i.val < arenaLen ck.en.env.names := hrecs.names i (slice_index_mem_fact ck.en.t hidx)
    obtain ⟨⟨r, t1⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hn1, hpre1, hr⟩ := terms_constant_phys_frame ht hn hiN hc
    obtain ⟨⟨r1, t2⟩, ha1, h⟩ := bind_eq_ok h
    obtain ⟨ht2, hn2, hpre2, hr1⟩ := terms_apps_phys_frame ht1 hn1 ha1
    obtain ⟨⟨r2, t3⟩, ha2, h⟩ := bind_eq_ok h
    obtain ⟨ht3, hn3, hpre3, hr2⟩ := terms_apps_phys_frame ht2 hn2 ha2
    obtain ⟨⟨r3, t4⟩, ha3, h⟩ := bind_eq_ok h
    obtain ⟨ht4, hn4, hpre4, hr3⟩ := terms_apps_phys_frame ht3 hn3 ha3
    obtain ⟨⟨r4, t5⟩, ha4, h⟩ := bind_eq_ok h
    obtain ⟨ht5, hn5, hpre5, hr4⟩ := terms_apps_phys_frame ht4 hn4 ha4
    obtain ⟨⟨fx, t6⟩, ha5, h⟩ := bind_eq_ok h
    obtain ⟨ht6, hn6, hpre6, hfx⟩ := terms_apps_phys_frame ht5 hn5 ha5
    obtain ⟨⟨r5, t7⟩, ha6, h⟩ := bind_eq_ok h
    obtain ⟨ht7, hn7, hpre7, hr5⟩ := terms_app_phys_frame ht6 hn6 ha6
    have hpre07 : TermsPrefix ck.en.t t7 :=
      hpre1.trans (hpre2.trans (hpre3.trans (hpre4.trans (hpre5.trans (hpre6.trans hpre7)))))
    have hle07 := (terms_prefix_lens ht ht7 hpre07).1
    have hle05 := (terms_prefix_lens ht ht5 (hpre1.trans (hpre2.trans (hpre3.trans (hpre4.trans hpre5))))).1
    obtain ⟨⟨i1, ck1⟩, hb, h⟩ := bind_eq_ok h
    have hpw : EnginePhysOK rows { ck.en with t := t7 } := enginePhysOK_withTerms hp ht7 hn7 hpre07
    obtain ⟨post, hpreb, kept, hi1, keepsNames⟩ := checker_bind_frame (ck := { ck with en := { ck.en with t := t7 } })
      hpw.terms (fun v hv => by change v.val < termLen t7.scope; have := hxs' v hv; omega) hr5 hb
    have henv1 : ck1.en.env = ck.en.env := by rw [kept]
    have hp1 : EnginePhysOK rows ck1.en := by
      refine ⟨post, ?_⟩
      rw [kept]
      exact { hpw.names with tNames := keepsNames hpw.names.tNames }
    obtain ⟨ihs1, hpush, h⟩ := bind_eq_ok h
    have hpushv := vec_push_val_phys hpush
    have hpre01 : TermsPrefix ck.en.t ck1.en.t := hpre07.trans hpreb
    have hle01 := (terms_prefix_lens ht hp1.terms.terms hpre01).1
    have hle71 := (terms_prefix_lens ht7 hp1.terms.terms hpreb).1
    obtain ⟨hpo, hpreo, henvo, hxo⟩ := ih _ _ _ _ h hp1
      (by rw [henv1]; exact hrecs.grow ht hp1.terms.terms hpre01)
      (fun e he => (hrest e he).mono hle01)
      (fun x hx => by
        rw [hpushv, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have := hihs x hx; omega
        · exact hi1)
    exact ⟨hpo, hpre01.trans hpreo, henvo.trans henv1, hxo⟩
  · cases Result.ok_injective hnext
    try dsimp only at h
    cases Result.ok_injective h
    exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl, hihs⟩

/-- `Checker.bind` keeps `EnginePhysOK`, extends the terms, keeps the environment, and returns an
in-range handle. -/
private theorem bind_step {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (hp : EnginePhysOK rows ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < termLen ck.en.t.scope)
    (hbody : body.val < termLen ck.en.t.scope)
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
      res.val < termLen ck'.en.t.scope := by
  obtain ⟨post, hpre, kept, hres, keepsNames⟩ := checker_bind_frame hp.terms hvars hbody h
  refine ⟨⟨post, ?_⟩, hpre, by rw [kept], hres⟩
  rw [kept]
  exact { hp.names with tNames := keepsNames hp.names.tNames }

/-- S6.4 `Recursors.rule`: constructs one computation rule
`λ params motives minors fields, minor fields ihs` with `rule.ctor = ctor`,
`rule.nfields = fields.length`, and in-range `rule.rhs`, preserving `EnginePhysOK`. -/
theorem recursors_rule_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {ctor minor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {rl : env.Rule} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hrecs : RecursorsWF ck.en.t (arenaLen ck.en.env.names) recs)
    (hmin : minor.val < termLen ck.en.t.scope)
    (hfs : ∀ f ∈ fields.val, f.val < termLen ck.en.t.scope)
    (hrec : ∀ entry ∈ recursive.val,
      entry.1.val < termLen ck.en.t.scope ∧
      (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
      (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope))
    (hcall : inductive.Recursors.rule recs ck ctor fields recursive minor = .ok (rl, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    rl.ctor = ctor ∧ rl.nfields.val = fields.val.length ∧
    rl.rhs.val < termLen ck'.en.t.scope := by
  unfold inductive.Recursors.rule at hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have ht := hp.terms.terms
  obtain ⟨⟨c, ihs⟩, hloop, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hpc, hprec, henvc, hihs⟩ := rule_loop_frame (rows := rows) recs _ _ _ _ hloop hp hrecs
    (fun e he => hrec e (by simpa using he)) (fun x hx => by simp [alloc.vec.Vec.new] at hx)
  have htc := hpc.terms.terms
  have hlec := (terms_prefix_lens ht htc hprec).1
  obtain ⟨⟨rhs, t⟩, ha1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨ht1, hn1, hpre1, hrhs⟩ := terms_apps_phys_frame htc hpc.names.tNames ha1
  obtain ⟨⟨rhs1, t1⟩, ha2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨ht2, hn2, hpre2, hrhs1⟩ := terms_apps_phys_frame ht1 hn1 ha2
  have hpre02 : TermsPrefix c.en.t t1 := hpre1.trans hpre2
  have hlec2 := (terms_prefix_lens htc ht2 hpre02).1
  have hle12 := (terms_prefix_lens ht1 ht2 hpre2).1
  have hpw : EnginePhysOK rows { c.en with t := t1 } := enginePhysOK_withTerms hpc ht2 hn2 hpre02
  have hrhs1' : rhs1.val < termLen t1.scope := hrhs1 (hrhs (by omega))
  obtain ⟨⟨rhs2, ck1⟩, hb1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp1, hpreb1, henv1, hr2⟩ := bind_step (ck := { c with en := { c.en with t := t1 } }) hpw
    (fun v hv => by change v.val < termLen t1.scope; have := hfs v hv; omega) hrhs1' hb1
  have hrecs1 : RecursorsWF ck1.en.t (arenaLen ck.en.env.names) recs :=
    hrecs.grow ht hp1.terms.terms (hprec.trans (hpre02.trans hpreb1))
  obtain ⟨⟨rhs3, ck2⟩, hb2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp2, hpreb2, henv2, hr3⟩ := bind_step hp1 hrecs1.minors hr2 hb2
  have hrecs2 := hrecs1.grow hp1.terms.terms hp2.terms.terms hpreb2
  obtain ⟨⟨rhs4, ck3⟩, hb3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp3, hpreb3, henv3, hr4⟩ := bind_step hp2 hrecs2.motives hr3 hb3
  have hrecs3 := hrecs2.grow hp2.terms.terms hp3.terms.terms hpreb3
  obtain ⟨⟨rhs5, ck4⟩, hb4, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp4, hpreb4, henv4, hr5⟩ := bind_step hp3 hrecs3.params hr4 hb4
  cases Result.ok_injective hcall
  refine ⟨hp4, hprec.trans (hpre02.trans (hpreb1.trans (hpreb2.trans (hpreb3.trans hpreb4)))),
    by rw [henv4, henv3, henv2, henv1]; exact henvc, rfl, by simp, hr5⟩

private theorem rules_loop_frame {rows : U32 → Option env.Decl} (self : inductive.Recursors)
    (cs : List inductive.Ctor) (b : Bool) (induct : U32) (first : Usize) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
        (core.slice.iter.Iter (alloc.vec.Vec U32 ×
          alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))))
      (ck : check.Checker) (rules : alloc.vec.Vec env.Rule)
      (out : alloc.vec.Vec env.Rule × check.Checker),
      inductive.Recursors.rules_loop self iter b ck induct first rules = .ok out →
      EnginePhysOK rows ck.en → RecursorsWF ck.en.t (arenaLen ck.en.env.names) self →
      (∀ c ∈ sliceRest iter.fst, c ∈ cs) →
      (∀ ca ∈ sliceRest iter.snd, CaIn (termLen ck.en.t.scope) ca) →
      (∀ rl ∈ rules.val, rl.rhs.val < termLen ck.en.t.scope ∧ ∃ c ∈ cs, rl.ctor = c.d.«name») →
      EnginePhysOK rows out.2.en ∧ TermsPrefix ck.en.t out.2.en.t ∧ out.2.en.env = ck.en.env ∧
        ∀ rl ∈ out.1.val, rl.rhs.val < termLen out.2.en.t.scope ∧ ∃ c ∈ cs, rl.ctor = c.d.«name» := by
  partial_induct inductive.Recursors.rules_loop
  intro loop ih iter ck rules out h hp hrecs hcs hcas hrules
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  try dsimp only at h
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨c, ca, rfl, hfst, hsnd⟩
  · cases Result.ok_injective h
    exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl, hrules⟩
  · have hc : c ∈ cs := hcs c (by rw [hfst]; exact List.mem_cons_self ..)
    have hcs1 : ∀ c' ∈ sliceRest iter1.fst, c' ∈ cs :=
      fun c' hc' => hcs c' (by rw [hfst]; exact List.mem_cons_of_mem _ hc')
    have hca : CaIn (termLen ck.en.t.scope) ca := hcas ca (by rw [hsnd]; exact List.mem_cons_self ..)
    have hcas1 : ∀ ca' ∈ sliceRest iter1.snd, CaIn (termLen ck.en.t.scope) ca' :=
      fun ca' hca' => hcas ca' (by rw [hsnd]; exact List.mem_cons_of_mem _ hca')
    obtain ⟨fields, recursive⟩ := ca
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    split at h
    · exact ih _ _ _ _ h hp hrecs hcs1 hcas1 hrules
    · obtain ⟨i1, -, h⟩ := bind_eq_ok h
      obtain ⟨minor, hmin, h⟩ := bind_eq_ok h
      have hminor : minor.val < termLen ck.en.t.scope := hrecs.minors minor (slice_index_mem_fact ck.en.t hmin)
      obtain ⟨⟨rl, ck1⟩, hrule, h⟩ := bind_eq_ok h
      obtain ⟨hp1, hpre1, henv1, hctor, -, hrhs⟩ := recursors_rule_spec (recs := { self with k := b })
        (fields := alloc.vec.Vec.deref fields) (recursive := alloc.vec.Vec.deref recursive) hp
        ⟨hrecs.names, hrecs.universes, hrecs.levels, hrecs.params, hrecs.motives, hrecs.minors⟩ hminor
        (fun f hf => hca.1 f (by simpa [alloc.vec.Vec.deref] using hf))
        (fun e he => hca.2 e (by simpa [alloc.vec.Vec.deref] using he)) hrule
      obtain ⟨rules1, hpush, h⟩ := bind_eq_ok h
      have hpushv := vec_push_val_phys hpush
      have hle := (terms_prefix_lens hp.terms.terms hp1.terms.terms hpre1).1
      obtain ⟨hpo, hpreo, henvo, hro⟩ := ih _ _ _ _ h hp1
        (by rw [henv1]; exact hrecs.grow hp.terms.terms hp1.terms.terms hpre1) hcs1
        (fun ca' hca' => (hcas1 ca' hca').mono hle)
        (fun r hr => by
          rw [hpushv, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · obtain ⟨h1, h2⟩ := hrules r hr; exact ⟨by omega, h2⟩
          · exact ⟨hrhs, c, hc, hctor⟩)
      exact ⟨hpo, hpre1.trans hpreo, henvo.trans henv1, hro⟩

/-- `Recursors.rules` keeps the engine invariant; every rule has an in-range right-hand side and the
name of one of `ctors` as its constructor. -/
private theorem rules_specW {rows : U32 → Option env.Decl} {recs : inductive.Recursors}
    {ck ck' : check.Checker} {induct : U32} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (hp : EnginePhysOK rows ck.en)
    (hrecs : RecursorsWF ck.en.t (arenaLen ck.en.env.names) recs)
    (hargs : ∀ ca ∈ ctorArgs.val, CaIn (termLen ck.en.t.scope) ca)
    (hcall : inductive.Recursors.rules recs ck induct ctors ctorArgs first = .ok (rules, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ rl ∈ rules.val, rl.rhs.val < termLen ck'.en.t.scope ∧ ∃ c ∈ ctors.val, rl.ctor = c.d.«name» := by
  unfold inductive.Recursors.rules at hcall
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  exact rules_loop_frame (rows := rows) recs ctors.val _ _ _ _ _ _ _ hcall hp hrecs
    (fun c hc => by simpa [sliceRest] using hc)
    (fun ca hca => hargs ca (by simpa [sliceRest] using hca))
    (fun rl hrl => by simp [alloc.vec.Vec.new] at hrl)

/-- S6.4b `Recursors.rules`: iterates `recursors_rule_spec` across all constructors of one
former, preserving `EnginePhysOK` and `TermsPrefix` and producing in-range `env.Rule` RHS handles. -/
theorem recursors_rules_spec {rows : U32 → Option env.Decl} {recs : inductive.Recursors}
    {ck ck' : check.Checker} {induct : U32} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (hp : EnginePhysOK rows ck.en)
    (hrecs : RecursorsWF ck.en.t (arenaLen ck.en.env.names) recs)
    (hargs : ∀ ca ∈ ctorArgs.val,
      (∀ f ∈ ca.1.val, f.val < termLen ck.en.t.scope) ∧
      (∀ entry ∈ ca.2.val, entry.1.val < termLen ck.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope)))
    (hcall : inductive.Recursors.rules recs ck induct ctors ctorArgs first = .ok (rules, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ rl ∈ rules.val, rl.rhs.val < termLen ck'.en.t.scope := by
  obtain ⟨hp', hpre, henv, hrl⟩ := rules_specW hp hrecs hargs hcall
  exact ⟨hp', hpre, henv, fun rl h => (hrl rl h).1⟩

private theorem declarations_loop_frame {rows : U32 → Option env.Decl} (self : inductive.Recursors)
    (inds : Slice inductive.Ind) (infos : Slice inductive.Info) (ctors : Slice inductive.Ctor)
    (ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))) (N : Nat)
    (hinds : ∀ ind ∈ inds.val, IndNamesIn N ind)
    (hctors : ∀ c ∈ ctors.val, CtorNamesIn N c) (b : Bool) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (ck : check.Checker) (generated : alloc.vec.Vec env.Decl) (minorIdx : Usize)
      (out : alloc.vec.Vec env.Decl × check.Checker),
      inductive.Recursors.declarations_loop self inds infos ctors ctorArgs iter b ck generated minorIdx =
        .ok out →
      EnginePhysOK rows ck.en → RecursorsWF ck.en.t N self → arenaLen ck.en.env.names = N →
      iter.iter.slice = inds → generated.val.length = iter.iter.i → iter.iter.i ≤ inds.val.length →
      (∀ info ∈ infos.val, InfoHandlesIn ck.en.t info) →
      (∀ ca ∈ ctorArgs.val, CaIn (termLen ck.en.t.scope) ca) →
      (∀ d ∈ generated.val, DeclHandlesIn ck.en.t d ∧ DeclNamesIn N d) →
      EnginePhysOK rows out.2.en ∧ TermsPrefix ck.en.t out.2.en.t ∧ out.2.en.env = ck.en.env ∧
        out.1.val.length = inds.val.length ∧
        ∀ d ∈ out.1.val, DeclHandlesIn out.2.en.t d ∧ DeclNamesIn N d := by
  partial_induct inductive.Recursors.declarations_loop
  intro loop ih iter ck generated minorIdx out h hp hrecs hN hsl hlen hile hinfos hcas hgen
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl1, hi1, -⟩
  · cases Result.ok_injective h
    refine ⟨hp, Layered.Check.TermsPrefix.refl _, rfl, ?_, hgen⟩
    rw [hlen]
    rw [hsl] at hge
    omega
  · dsimp only at h
    have hmem : iter.iter.slice.val[iter.iter.i] ∈ inds.val := by rw [← hsl]; exact List.getElem_mem _
    generalize iter.iter.slice.val[iter.iter.i] = ind at h hmem
    have hnI := hinds ind hmem
    have ht := hp.terms.terms
    have hn := hp.names.tNames
    obtain ⟨info, hinfo, h⟩ := bind_eq_ok h
    have hI := hinfos info (slice_index_mem_fact ck.en.t hinfo)
    obtain ⟨⟨ret, t⟩, ha1, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hn1, hpre1, hret⟩ := terms_apps_phys_frame ht hn ha1
    obtain ⟨⟨ret1, t1⟩, ha2, h⟩ := bind_eq_ok h
    obtain ⟨ht2, hn2, hpre2, hret1⟩ := terms_app_phys_frame ht1 hn1 ha2
    have hpre02 : TermsPrefix ck.en.t t1 := hpre1.trans hpre2
    have hle02 := (terms_prefix_lens ht ht2 hpre02).1
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1v : s1.val = [info.major] := by
      simp only [lift, Array.to_slice, bind_ok] at hs1
      cases Result.ok_injective hs1
      rfl
    have hpw : EnginePhysOK rows { ck.en with t := t1 } := enginePhysOK_withTerms hp ht2 hn2 hpre02
    obtain ⟨⟨ty, ck1⟩, hb1, h⟩ := bind_eq_ok h
    obtain ⟨hp1, hpreb1, henv1, hty⟩ := bind_step (ck := { ck with en := { ck.en with t := t1 } }) hpw
      (fun v hv => by
        change v.val < termLen t1.scope
        rw [hs1v, List.mem_singleton] at hv; subst hv; have := hI.major; omega) hret1 hb1
    have hpre01 : TermsPrefix ck.en.t ck1.en.t := hpre02.trans hpreb1
    have hle01 := (terms_prefix_lens ht hp1.terms.terms hpre01).1
    obtain ⟨⟨ty1, ck2⟩, hb2, h⟩ := bind_eq_ok h
    obtain ⟨hp2, hpreb2, henv2, hty1⟩ := bind_step hp1
      (fun v hv => by have := hI.indices v (by simpa [alloc.vec.Vec.deref] using hv); omega) hty hb2
    have hrecs2 := hrecs.grow ht hp2.terms.terms (hpre01.trans hpreb2)
    obtain ⟨⟨ty2, ck3⟩, hb3, h⟩ := bind_eq_ok h
    obtain ⟨hp3, hpreb3, henv3, hty2⟩ := bind_step hp2 hrecs2.minors hty1 hb3
    have hrecs3 := hrecs2.grow hp2.terms.terms hp3.terms.terms hpreb3
    obtain ⟨⟨ty3, ck4⟩, hb4, h⟩ := bind_eq_ok h
    obtain ⟨hp4, hpreb4, henv4, hty3⟩ := bind_step hp3 hrecs3.motives hty2 hb4
    have hrecs4 := hrecs3.grow hp3.terms.terms hp4.terms.terms hpreb4
    obtain ⟨⟨ty4, ck5⟩, hb5, h⟩ := bind_eq_ok h
    obtain ⟨hp5, hpreb5, henv5, hty4⟩ := bind_step hp4 hrecs4.params hty3 hb5
    have hrecs5 := hrecs4.grow hp4.terms.terms hp5.terms.terms hpreb5
    have henv05 : ck5.en.env = ck.en.env := by rw [henv5, henv4, henv3, henv2, henv1]
    have hpre05 : TermsPrefix ck.en.t ck5.en.t :=
      hpre01.trans (hpreb2.trans (hpreb3.trans (hpreb4.trans hpreb5)))
    have hle05 := (terms_prefix_lens ht hp5.terms.terms hpre05).1
    obtain ⟨⟨rules, ck6⟩, hrules, h⟩ := bind_eq_ok h
    obtain ⟨hp6, hpre6, henv6, hrl⟩ := rules_specW (recs := { self with k := b }) hp5
      (by rw [henv05, hN]; exact ⟨hrecs5.names, hrecs5.universes, hrecs5.levels, hrecs5.params,
        hrecs5.motives, hrecs5.minors⟩)
      (fun ca hca => (hcas ca hca).mono hle05) hrules
    have hle56 := (terms_prefix_lens hp5.terms.terms hp6.terms.terms hpre6).1
    obtain ⟨mi1, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2N : i2.val < N := hrecs.names i2 (slice_index_mem_fact ck.en.t hi2)
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hvv : v.val = self.universes.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 self.universes (fun _ _ => rfl)
      rw [hv, WP.spec_ok] at hsp
      exact (congrArg Slice.val hsp).symm
    obtain ⟨i3, -, h⟩ := bind_eq_ok h
    obtain ⟨gen1, hg1, h⟩ := bind_eq_ok h
    have hg1v := vec_push_val_phys hg1
    have hpre06 : TermsPrefix ck.en.t ck6.en.t := hpre05.trans hpre6
    have hle06 := (terms_prefix_lens ht hp6.terms.terms hpre06).1
    have henv06 : ck6.en.env = ck.en.env := henv6.trans henv05
    obtain ⟨hpo, hpreo, henvo, hleno, hdo⟩ := ih _ _ _ _ _ h hp6
      (hrecs.grow ht hp6.terms.terms hpre06) (by rw [henv06, hN]) (by rw [hsl1, hsl])
      (by rw [hg1v, List.length_append, hlen, hi1]; rfl)
      (by rw [hi1]; rw [hsl] at hlt; omega)
      (fun info' hinfo' => by
        have := hinfos info' hinfo'
        exact ⟨fun i hi => by have := this.indices i hi; omega, by have := this.major; omega,
          by have := this.motive; omega⟩)
      (fun ca hca => (hcas ca hca).mono hle06)
      (fun d hd => by
        rw [hg1v, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · obtain ⟨h1, h2⟩ := hgen d hd
          exact ⟨declHandlesIn_of_prefix h1 ht hp6.terms.terms hpre06, h2⟩
        · refine ⟨⟨by simp only; omega, fun r hr => (hrl r hr).1⟩, hi2N, ?_, ?_⟩
          · intro p hp'
            simp only at hp'
            rw [hvv] at hp'
            exact hrecs.universes p hp'
          · refine ⟨hnI.1.1, fun r hr => ?_⟩
            obtain ⟨-, c, hc, hrc⟩ := hrl r hr
            rw [hrc]
            exact (hctors c hc).1.1)
    exact ⟨hpo, hpre06.trans hpreo, henvo.trans henv06, hleno, hdo⟩

/-- S6.5 `Recursors.declarations`: chains `recursors_rules_spec` with motive/minor/major binders
to emit one `Kind.Recursor` `env.Decl` per former, preserving `EnginePhysOK`. -/
theorem recursors_declarations_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {decls : alloc.vec.Vec env.Decl} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hrecs : RecursorsWF ck.en.t (arenaLen ck.en.env.names) recs)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind ∧ IndNamesIn (arenaLen ck.en.env.names) ind)
    (hinfos : ∀ info ∈ infos.val, InfoHandlesIn ck.en.t info)
    (hctors : ∀ c ∈ ctors.val, CtorNamesIn (arenaLen ck.en.env.names) c)
    (hargs : ∀ ca ∈ ctorArgs.val,
      (∀ f ∈ ca.1.val, f.val < termLen ck.en.t.scope) ∧
      (∀ entry ∈ ca.2.val, entry.1.val < termLen ck.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope)))
    (hcall : inductive.Recursors.declarations recs ck inds infos ctors ctorArgs = .ok (decls, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    decls.val.length = inds.val.length ∧
    ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d ∧ DeclNamesIn (arenaLen ck'.en.env.names) d := by
  unfold inductive.Recursors.declarations at hcall
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨hpo, hpre, henv, hlen, hd⟩ := declarations_loop_frame (rows := rows) recs inds infos ctors ctorArgs
    (arenaLen ck.en.env.names) (fun ind h => (hinds ind h).2) hctors _ _ _ _ _ _ hcall hp hrecs rfl rfl
    (by simp [alloc.vec.Vec.new]) (by simp) hinfos hargs (fun d h => by simp [alloc.vec.Vec.new] at h)
  exact ⟨hpo, hpre, henv, hlen, fun d h => by rw [henv]; exact hd d h⟩

/-- S6.6 `recursor_declarations`: top-level generator assembling `binder_locals`, `motive_infos`,
`minor_premises`, and `Recursors.declarations` (`GenerateViewsT` equality), preserving
`EnginePhysOK`. -/
theorem recursor_declarations_sim {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {kFlag : Bool} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind ∧ IndNamesIn (arenaLen ck.en.env.names) ind)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c ∧ CtorNamesIn (arenaLen ck.en.env.names) c)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen ck.en.env.names)
    (hrecp : ∀ p ∈ recps.val, p.val < arenaLen ck.en.env.names)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.recursor_declarations ck inds ctors shapes recnames recps levels kFlag elim =
      .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ decls, r = .Ok decls →
      decls.val.length = inds.val.length ∧
      ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d ∧ DeclNamesIn (arenaLen ck'.en.env.names) d := by
  suffices CkStep rows ck ck' ∧ ∀ decls, r = .Ok decls →
      decls.val.length = inds.val.length ∧
      ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d ∧ DeclNamesIn (arenaLen ck'.en.env.names) d from
    ⟨this.1.1, this.1.2.1, this.1.2.2, this.2⟩
  unfold inductive.recursor_declarations at hcall
  obtain ⟨⟨reclevels, t⟩, hpl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨ht0, hn0, hpre0, hrl⟩ := terms_param_levels_frame hp.terms.terms hp.names.tNames hrecp hpl
  have hs0 := ckStep_withTerms hp ht0 hn0 hpre0
  have hle0 : termLen ck.en.t.scope ≤ termLen t.scope := hs0.termLen_le hp
  have hlel0 := (terms_prefix_lens hp.terms.terms ht0 hpre0).2
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
  have hmi := slice_index_mem_fact ck.en.t hi
  obtain ⟨⟨r1, ck1⟩, h1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hp1, hpre1, henv1, hr1⟩ := binder_locals_phys_frame hs0.1
    (by have := (hinds i hmi).1.1; change i.d.ty.val < termLen t.scope; omega) h1
  have hs1 : CkStep rows _ ck1 := ⟨hp1, hpre1, henv1⟩
  have hs01 := hs0.trans hs1
  have hle1 := hs01.termLen_le hp
  have hlel1 := (terms_prefix_lens hp.terms.terms hp1.terms.terms hs01.2.1).2
  cases r1 with
  | Err _ => cases Result.ok_injective hcall; exact ⟨hs01, fun _ hr => by cases hr⟩
  | Ok val =>
    obtain ⟨-, hval⟩ := hr1 val rfl
    reduce_lets hcall
    obtain ⟨⟨r2, ck2⟩, h2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hp2, hpre2, henv2, hr2⟩ := motive_infos_phys_frame hp1
      (fun ind hind => ⟨declHandlesIn_of_prefix (hinds ind hind).1 hp.terms.terms hp1.terms.terms hs01.2.1,
        by rw [hs01.2.2]; exact (hinds ind hind).2.1.1⟩)
      (fun p hp' => hval p (by simpa [alloc.vec.Vec.deref] using hp'))
      (fun l hl => by have := hls l hl; omega) (by omega) h2
    have hs2 : CkStep rows ck1 ck2 := ⟨hp2, hpre2, henv2⟩
    have hs02 := hs01.trans hs2
    have hle2 := hs02.termLen_le hp
    have hle12 := hs2.termLen_le hp1
    have hlel2 := (terms_prefix_lens hp.terms.terms hp2.terms.terms hs02.2.1).2
    cases r2 with
    | Err _ => cases Result.ok_injective hcall; exact ⟨hs02, fun _ hr => by cases hr⟩
    | Ok val1 =>
      obtain ⟨-, hval1⟩ := hr2 val1 rfl
      reduce_lets hcall
      obtain ⟨i2, hi2, hcall⟩ := bind_eq_ok hcall
      obtain ⟨m, hm, hcall⟩ := bind_eq_ok hcall
      obtain ⟨motives, hmot, hcall⟩ := bind_eq_ok hcall
      have hmotv : motives.val = (sliceRest i2).map (·.motive) := by
        simp only [core.iter.traits.iterator.Iterator.map.default] at hm
        cases Result.ok_injective hm
        exact Layered.Check.collect_map_slice (g := fun info : inductive.Info => info.motive)
          (fun c x => ⟨c, rfl⟩) hmot
      have hi2r : sliceRest i2 = val1.val := by
        unfold core.slice.Slice.iter at hi2
        cases Result.ok_injective hi2
        simp [sliceRest, alloc.vec.Vec.deref]
      have hmotb : ∀ x ∈ motives.val, x.val < termLen ck2.en.t.scope := by
        intro x hx
        rw [hmotv, hi2r, List.mem_map] at hx
        obtain ⟨info, hinfo, rfl⟩ := hx
        exact (hval1 info hinfo).motive
      obtain ⟨⟨r3, ck3⟩, h3, hcall⟩ := bind_eq_ok hcall
      obtain ⟨hp3, hpre3, henv3, hr3⟩ := minor_premises_phys_frame hp2
        (fun c hc => ⟨declHandlesIn_of_prefix (hctors c hc).1 hp.terms.terms hp2.terms.terms hs02.2.1,
          by rw [hs02.2.2]; exact (hctors c hc).2.1.1⟩)
        (fun sh hsh' o ho e n hon => by have := hsh sh hsh' o ho e n hon; omega)
        (fun ind hind => declHandlesIn_of_prefix (hinds ind hind).1 hp.terms.terms hp2.terms.terms hs02.2.1)
        (fun p hp' => by have := hval p (by simpa [alloc.vec.Vec.deref] using hp'); omega)
        (fun l hl => by have := hls l hl; omega)
        (fun x hx => hmotb x (by simpa [alloc.vec.Vec.deref] using hx)) h3
      have hs3 : CkStep rows ck2 ck3 := ⟨hp3, hpre3, henv3⟩
      have hs03 := hs02.trans hs3
      have hle23 := hs3.termLen_le hp2
      have hle3 := hs03.termLen_le hp
      cases r3 with
      | Err _ => cases Result.ok_injective hcall; exact ⟨hs03, fun _ hr => by cases hr⟩
      | Ok val2 =>
        obtain ⟨minors, cargs⟩ := val2
        obtain ⟨-, -, hminb, hcab⟩ := hr3 minors cargs rfl
        reduce_lets hcall
        obtain ⟨⟨v, ck4⟩, h4, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall
        have hN3 : arenaLen ck3.en.env.names = arenaLen ck.en.env.names := by rw [hs03.2.2]
        have hlelt3 := (terms_prefix_lens ht0 hp3.terms.terms ((hs1.trans hs2).trans hs3).2.1).2
        obtain ⟨hp4, hpre4, henv4, hlen4, hd4⟩ := recursors_declarations_spec (rows := rows) hp3
          ⟨fun n hn => by rw [hN3]; exact hrecn n hn,
           fun u hu => by rw [hN3]; exact hrecp u hu,
           fun l hl => by have := hrl l (by simpa [alloc.vec.Vec.deref] using hl); omega,
           fun p hp' => by have := hval p (by simpa [alloc.vec.Vec.deref] using hp'); omega,
           fun m hm' => by have := hmotb m (by simpa [alloc.vec.Vec.deref] using hm'); omega,
           fun m hm' => hminb m (by simpa [alloc.vec.Vec.deref] using hm')⟩
          (fun ind hind => ⟨declHandlesIn_of_prefix (hinds ind hind).1 hp.terms.terms hp3.terms.terms hs03.2.1,
            by rw [hN3]; exact (hinds ind hind).2⟩)
          (fun info hinfo => (hval1 info (by simpa [alloc.vec.Vec.deref] using hinfo)).grow hle23)
          (fun c hc => by rw [hN3]; exact (hctors c hc).2)
          (fun ca hca => hcab ca (by simpa [alloc.vec.Vec.deref] using hca)) h4
        exact ⟨hs03.trans ⟨hp4, hpre4, henv4⟩, fun decls hd => by cases hd; exact ⟨hlen4, hd4⟩⟩

/-- S6.7 `without_rules`: strips `rules` from each recursor declaration without altering `name`,
`params`, `ty`, `unsafe_`, or `partial`. -/
theorem without_rules_spec {recs : Slice env.Decl} {out : alloc.vec.Vec env.Decl}
    (hcall : inductive.without_rules recs = .ok out) :
    out.val.length = recs.val.length ∧
    ∀ (i : Nat) (d d' : env.Decl),
      recs.val[i]? = some d → out.val[i]? = some d' →
      d'.«name» = d.«name» ∧ d'.params = d.params ∧ d'.ty = d.ty ∧
      d'.unsafe_ = d.unsafe_ ∧ d'.«partial» = d.«partial» := by
  have h := Layered.Check.without_rules_val hcall
  refine ⟨by rw [h, List.length_map], fun i d d' hd hd' => ?_⟩
  rw [h, List.getElem?_map, hd, Option.map_some, Option.some.injEq] at hd'
  subst hd'
  unfold Layered.Check.clearRules
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end

private theorem whnfFieldsLoopStep (rows : U32 → Option env.Decl) :
    ∀ (ck : check.Checker) (ty : U32) (fields : alloc.vec.Vec U32) ev ctx out,
      inductive.whnf_fields_loop ck ty fields ev ctx = .ok out →
      EnginePhysOK rows ck.en → ty.val < termLen ck.en.t.scope →
      CkStep rows ck out.2 ∧ ∀ fs rest, out.1 = .Ok (fs, rest) → rest.val < termLen out.2.en.t.scope := by
  partial_induct inductive.whnf_fields_loop
  intro loop ih ck ty fields ev ctx out call hp hty
  obtain ⟨⟨r, mid⟩, telescope, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  unfold check.Checker.telescope at telescope
  obtain ⟨step, restIn⟩ := checker_telescope_loop_frame
    inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
    (fun _ _ => True) (by
      intro cap curr i dom binder out _ call phys domIn _
      obtain ⟨⟨answer, finish, cap'⟩, callback, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      unfold inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
      reduce_lets callback
      obtain ⟨⟨a, middle⟩, strip, callback⟩ := Leap.Refinement.Fixpoint.bind_eq_ok callback
      obtain ⟨stripPhys, stripPre, stripEnv, aIn⟩ := unannotated_phys_frame phys domIn strip
      have stripStep : CkStep rows curr middle := ⟨stripPhys, stripPre, stripEnv⟩
      obtain ⟨⟨x, last⟩, localCall, callback⟩ := Leap.Refinement.Fixpoint.bind_eq_ok callback
      obtain ⟨step, bound⟩ := checker_local_step stripPhys aIn (fun _ no => by cases no) localCall
      cases Result.ok_injective callback
      exact ⟨stripStep.trans step, (fun _ eq => by cases eq; exact bound), trivial⟩)
    (fun _ _ _ _ _ _ => trivial) ck () _ ty (r, mid) telescope hp hty (by simp [alloc.vec.Vec.new]) trivial
  obtain ⟨choice, selected, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have branch : match choice with
      | .inl out => CkStep rows ck out.2 ∧ ∀ fs rest, out.1 = .Ok (fs, rest) → rest.val < termLen out.2.en.t.scope
      | .inr out => CkStep rows ck out.1 ∧ out.2.1.val < termLen out.1.en.t.scope := by
    cases r with
    | Err error => cases Result.ok_injective selected; exact ⟨step, fun _ _ no => by cases no⟩
    | Ok value =>
      obtain ⟨fs, rest⟩ := value
      reduce_lets selected
      obtain ⟨_, _, selected⟩ := Leap.Refinement.Fixpoint.bind_eq_ok selected
      obtain ⟨⟨rr, ck1⟩, whnf, selected⟩ := Leap.Refinement.Fixpoint.bind_eq_ok selected
      obtain ⟨whnfStep, valIn⟩ := checker_whnf_step step.1 (restIn fs rest rfl).2 whnf
      have all := step.trans whnfStep
      obtain ⟨b, dispatch, selected⟩ := Leap.Refinement.Fixpoint.bind_eq_ok selected
      have dispatched : match b with
          | .inl out => CkStep rows ck out.2 ∧ ∀ fs ret, out.1 = .Ok (fs, ret) → ret.val < termLen out.2.en.t.scope
          | .inr out => CkStep rows ck out.1 ∧ out.2.1.val < termLen out.1.en.t.scope := by
        cases rr with
        | Err error => cases Result.ok_injective dispatch; exact ⟨all, fun _ _ no => by cases no⟩
        | Ok val =>
          iterate 3 obtain ⟨_, _, dispatch⟩ := Leap.Refinement.Fixpoint.bind_eq_ok dispatch
          split at dispatch
          · cases Result.ok_injective dispatch
            exact ⟨all, valIn val rfl⟩
          · cases Result.ok_injective dispatch
            exact ⟨all, fun _ _ eq => by cases eq; exact valIn val rfl⟩
      cases b <;> cases Result.ok_injective selected <;> exact dispatched
  cases choice with
  | inl pair => cases Result.ok_injective call; exact branch
  | inr tuple =>
    obtain ⟨ck1, ty1, fs, ev1, ctx1⟩ := tuple
    obtain ⟨step, bound⟩ := branch
    obtain ⟨tail, result⟩ := ih ck1 ty1 fs ev1 ctx1 out call step.1 bound
    exact ⟨step.trans tail, result⟩

private theorem recursorParamSliceIn {ps short : Slice U32} {stop : Usize}
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32)
      ps { «end» := stop } = .ok short) :
    ∀ x ∈ short.val, x ∈ ps.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice at cut
  dsimp only at cut
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at cut
  split at cut
  · cases Result.ok_injective cut
    intro x mem
    rw [Slice.from_val] at mem
    exact List.mem_of_mem_take mem
  · exact (fail_not_ok cut).elim

/-- S6.8a `RecursorApp.check_rule`: verifies one computation rule's RHS type preservation in `ck`,
requiring `RecursorAppWF` and in-range `rule.rhs` (`inductive.rs:2078, 2090-2096`), preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem recursor_app_check_rule_phys_frame {rows : U32 → Option env.Decl}
    {app : inductive.RecursorApp} {ck ck' : check.Checker} {rule : env.Rule}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows)
    (happ : RecursorAppWF ck.en.t (arenaLen ck.en.env.names) app)
    (hrhs : rule.rhs.val < termLen ck.en.t.scope ∧ rule.ctor.val < arenaLen ck.en.env.names)
    (hcall : inductive.RecursorApp.check_rule app ck rule = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  unfold inductive.RecursorApp.check_rule at hcall
  obtain ⟨ctor, read, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  have same : CkStep rows ck ck := ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
  cases ctor with
  | Err error => cases Result.ok_injective hcall; exact same
  | Ok d =>
    have found := (env_get_rows hp.names.envRows rule.ctor d).mp read
    have dIn := hh rule.ctor d found
    have dName := (hp.names.envNames rule.ctor d found).1
    reduce_lets hcall
    split at hcall
    · rename_i parent np idx kind
      split at hcall
      · obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        cases Result.ok_injective hcall
        exact same
      · reduce_lets hcall
        split at hcall
        · obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          cases Result.ok_injective hcall
          exact same
        · obtain ⟨⟨ty, t⟩, instantiate, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨ht, htNames, hpre, hty⟩ := terms_instantiate_levels_phys_frame hp.terms.terms hp.names.tNames
            dIn.1 happ.inductLevels instantiate
          have step := ckStep_withTerms hp ht htNames hpre
          obtain ⟨⟨rr, ck1⟩, telescope, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          erw [check.Checker.telescope.eq_def] at telescope
          obtain ⟨tel, telIn⟩ := checker_telescope_loop_frame
            inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
            (fun (cap : inductive.RecursorApp.check_rule.closure) ck =>
              ∀ x ∈ cap.1.val, x.val < termLen ck.en.t.scope) (by
                intro cap curr i dom binder out capIn call phys _ _
                obtain ⟨⟨res, cap', ck'⟩, cb, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
                cases Result.ok_injective call
                unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at cb
                obtain ⟨ps, limit⟩ := cap
                reduce_lets cb
                obtain ⟨short, cut, cb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok cb
                obtain ⟨o, oRead, cb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok cb
                obtain ⟨o', copied, cb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok cb
                have eq : o' = o := by
                  cases o <;> (simp only [core.option.OptionShared0T.copied] at copied; exact (Result.ok_injective copied).symm)
                have atSlice := Layered.Check.core_slice_get_eq oRead
                cases Result.ok_injective cb
                refine ⟨⟨phys, Layered.Check.TermsPrefix.refl _, rfl⟩, fun x hx => ?_, capIn⟩
                cases hx
                rw [atSlice] at eq
                exact capIn x (recursorParamSliceIn cut x (List.mem_of_getElem? eq.symm)))
            (fun _ _ _ bound phys step _ mem => (bound _ mem).trans_le (step.termLen_le phys))
            _ (app.induct_args, np) _ ty (rr, ck1) telescope step.1 hty
            (by simp [alloc.vec.Vec.new]) (fun a mem => (happ.inductArgs a mem).trans_le (step.termLen_le hp))
          have opened := step.trans tel
          cases rr with
          | Err error => cases Result.ok_injective hcall; exact opened
          | Ok pair =>
            obtain ⟨ps, ty1⟩ := pair
            reduce_lets hcall
            split at hcall
            · obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              cases Result.ok_injective hcall
              exact opened
            · obtain ⟨⟨rr, ck2⟩, whnf, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              obtain ⟨whnfStep, whnfIn⟩ := whnfFieldsLoopStep rows ck1 ty1 _ _ _ (rr, ck2) whnf
                opened.1 (telIn ps ty1 rfl).2
              have start := opened.trans whnfStep
              cases rr with
              | Err error => cases Result.ok_injective hcall; exact start
              | Ok pair =>
                obtain ⟨fields, rest⟩ := pair
                reduce_lets hcall
                iterate 2 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                split at hcall
                · obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  cases Result.ok_injective hcall
                  exact start
                · obtain ⟨⟨cf, t1⟩, const, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨p1, n1, g1, cfIn⟩ := terms_constant_phys_frame start.1.terms.terms
                    start.1.names.tNames (start.2.2.symm ▸ dName) const
                  obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨⟨cv, t2⟩, app1, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨p2, n2, g2, cvIn⟩ := terms_apps_phys_frame p1 n1 app1
                  obtain ⟨⟨cv1, t3⟩, app2, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨p3, n3, g3, _⟩ := terms_apps_phys_frame p2 n2 app2
                  obtain ⟨⟨rf, t4⟩, constR, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨p4, n4, g4, rfIn⟩ := terms_constant_phys_frame p3 n3
                    (start.2.2.symm ▸ happ.name) constR
                  obtain ⟨⟨lhs, t5⟩, app3, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨p5, n5, g5, lhsIn⟩ := terms_apps_phys_frame p4 n4 app3
                  iterate 2 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨⟨lhs1, t6⟩, app4, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨p6, n6, g6, _⟩ := terms_apps_phys_frame p5 n5 app4
                  obtain ⟨⟨lhs2, t7⟩, app5, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨p7, n7, g7, lhsIn⟩ := terms_app_phys_frame p6 n6 app5
                  have buildLhs := ckStep_withTerms start.1 p7 n7 (g1.trans (g2.trans (g3.trans
                    (g4.trans (g5.trans (g6.trans g7))))))
                  obtain ⟨⟨lhsType, ck3⟩, lhsInfer, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                  obtain ⟨inferLhs, lhsTypeIn⟩ := checker_infer_step buildLhs.1 lhsIn lhsInfer
                  have left := (start.trans buildLhs).trans inferLhs
                  cases lhsType with
                  | Err error => cases Result.ok_injective hcall; exact left
                  | Ok lhsTy =>
                    obtain ⟨⟨rhs, t8⟩, rhsApply, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                    obtain ⟨p8, n8, g8, rhsIn⟩ := terms_apps_phys_frame left.1.terms.terms left.1.names.tNames rhsApply
                    obtain ⟨⟨rhs1, t9⟩, rhsApply1, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                    obtain ⟨p9, n9, g9, rhsIn1⟩ := terms_apps_phys_frame p8 n8 rhsApply1
                    have buildRhs := ckStep_withTerms left.1 p9 n9 (g8.trans g9)
                    obtain ⟨⟨rhsType, ck4⟩, rhsInfer, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                    obtain ⟨inferRhs, rhsTypeIn⟩ := checker_infer_step buildRhs.1
                      (rhsIn1 (rhsIn (hrhs.1.trans_le (left.termLen_le hp)))) rhsInfer
                    have rhsStep := buildRhs.trans inferRhs
                    have right := left.trans rhsStep
                    cases rhsType with
                    | Err error => cases Result.ok_injective hcall; exact right
                    | Ok rhsTy =>
                      obtain ⟨⟨equal, ck5⟩, compare, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                      have done := right.trans (checker_defeq_step right.1 (rhsTypeIn rhsTy rfl)
                        ((lhsTypeIn lhsTy rfl).trans_le (rhsStep.termLen_le left.1)) compare)
                      cases equal with
                      | Err error => cases Result.ok_injective hcall; exact done
                      | Ok b =>
                        reduce_lets hcall
                        split at hcall
                        · cases Result.ok_injective hcall
                          exact done
                        · simp only [lift, bind_ok] at hcall
                          iterate 7 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
                          cases Result.ok_injective hcall
                          exact done
    · obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases Result.ok_injective hcall
      exact same

private theorem recursorAppWF_mono {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {app : inductive.RecursorApp} (hp : EnginePhysOK rows ck.en) (step : CkStep rows ck ck')
    (wf : RecursorAppWF ck.en.t (arenaLen ck.en.env.names) app) :
    RecursorAppWF ck'.en.t (arenaLen ck'.en.env.names) app := by
  obtain ⟨terms, levels⟩ := terms_prefix_lens hp.terms.terms step.1.terms.terms step.2.1
  rw [step.2.2]
  exact ⟨wf.name, wf.induct, fun _ mem => (wf.levels _ mem).trans_le levels,
    fun _ mem => (wf.inductLevels _ mem).trans_le levels, fun _ mem => (wf.pref _ mem).trans_le terms,
    fun _ mem => (wf.inductArgs _ mem).trans_le terms⟩

private theorem recursorRulesLoopPhys (rows : U32 → Option env.Decl) (app : inductive.RecursorApp) :
    ∀ (it : core.slice.iter.Iter env.Rule) (ck : check.Checker) out,
      inductive.recursor_rules_preserve_types_loop it ck app = .ok out →
      EnginePhysOK rows ck.en → EnvHandlesIn ck.en.t rows →
      RecursorAppWF ck.en.t (arenaLen ck.en.env.names) app →
      (∀ rule ∈ sliceRest it, rule.rhs.val < termLen ck.en.t.scope ∧
        rule.ctor.val < arenaLen ck.en.env.names) →
      match out with
      | .inl done => CkStep rows ck done
      | .inr (_, done) => CkStep rows ck done := by
  partial_induct inductive.recursor_rules_preserve_types_loop
  intro loop ih it ck out call hp hh wf rules
  obtain ⟨⟨item, it'⟩, iter, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨hp, Layered.Check.TermsPrefix.refl _, rfl⟩
  | some rule =>
    have mem : rule ∈ sliceRest it := List.mem_of_mem_head? head.symm
    obtain ⟨⟨r, mid⟩, checked, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have step : CkStep rows ck mid := recursor_app_check_rule_phys_frame hp hh wf (rules rule mem) checked
    cases r with
    | Err error => cases Result.ok_injective call; exact step
    | Ok value =>
      have handles := envHandlesIn_mono_terms hp.terms.terms.store.terms.store
        step.1.terms.terms.store.terms.store hp.terms.terms.levels.mem step.1.terms.terms.levels.mem hh step.2.1
      have tailRules : ∀ rule ∈ sliceRest it', rule.rhs.val < termLen mid.en.t.scope ∧
          rule.ctor.val < arenaLen mid.en.env.names := by
        intro rule mem
        obtain ⟨hrhs, hctor⟩ := rules rule (sliceRest_tail_mem tail mem)
        exact ⟨hrhs.trans_le (step.termLen_le hp), step.2.2.symm ▸ hctor⟩
      have done := ih it' mid out call step.1 handles (recursorAppWF_mono hp step wf) tailRules
      cases out with
      | inl finish => exact step.trans done
      | inr finish => exact step.trans done

/-- S6.8b `recursor_rules_preserve_types`: opens the recursor's parameters/motives/minors and
checks every rule via `recursor_app_check_rule_phys_frame`, requiring both `DeclHandlesIn` and
`DeclNamesIn` (`inductive.rs:2011, 2036, 2093`), preserving `EnginePhysOK`. -/
theorem recursor_rules_preserve_types_phys_frame {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows)
    (hd : DeclHandlesIn ck.en.t d ∧ DeclNamesIn (arenaLen ck.en.env.names) d)
    (hcall : inductive.recursor_rules_preserve_types ck d = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  unfold inductive.recursor_rules_preserve_types at hcall
  split at hcall
  · rename_i np ni nm nn rules k parent kind
    obtain ⟨⟨us, t⟩, levels, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    have paramNames (p : U32) (mem : p ∈ (alloc.vec.Vec.deref d.params).val) :
        p.val < arenaLen ck.en.env.names := hd.2.2.1 p (by simpa [alloc.vec.Vec.deref] using mem)
    obtain ⟨termPhys, termNames, pre, levelsIn⟩ := terms_param_levels_frame
      hp.terms.terms hp.names.tNames paramNames levels
    have step := ckStep_withTerms hp termPhys termNames pre
    obtain ⟨⟨sort, ck1⟩, infer, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨inferStep, _⟩ := checker_infer_sort_step step.1
      (hd.1.1.trans_le (step.termLen_le hp)) infer
    have total := step.trans inferStep
    cases sort with
    | Err error => cases Result.ok_injective hcall; exact total
    | Ok level =>
      iterate 3 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      obtain ⟨⟨opened, ck2⟩, telescope, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      unfold check.Checker.telescope at telescope
      obtain ⟨telStep, openedIn⟩ := checker_telescope_loop_frame
        inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
        (fun _ _ => True) (by
          intro cap mid i dom binder out _ call phys domIn _
          obtain ⟨⟨res, finish, cap'⟩, callback, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          cases Result.ok_injective call
          unfold inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at callback
          reduce_lets callback
          split at callback
          · obtain ⟨⟨v, next⟩, localCall, callback⟩ := Leap.Refinement.Fixpoint.bind_eq_ok callback
            cases Result.ok_injective callback
            obtain ⟨step, hv⟩ := checker_local_step phys domIn (fun _ impossible => by cases impossible) localCall
            exact ⟨step, (fun _ got => by cases got; exact hv), trivial⟩
          · cases Result.ok_injective callback
            exact ⟨⟨phys, Layered.Check.TermsPrefix.refl _, rfl⟩, (fun _ bad => by cases bad), trivial⟩)
        (fun _ _ _ _ _ _ => trivial) ck1 _ _ d.ty (opened, ck2)
        telescope total.1 (hd.1.1.trans_le (total.termLen_le hp))
        (by simp [alloc.vec.Vec.new]) trivial
      have ready := total.trans telStep
      cases opened with
      | Err error => cases Result.ok_injective hcall; exact ready
      | Ok pair =>
        obtain ⟨pref, rest⟩ := pair
        obtain ⟨prefixIn, restIn⟩ := openedIn pref rest rfl
        reduce_lets hcall
        split at hcall
        · obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          cases Result.ok_injective hcall
          exact ready
        · iterate 2 obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨trimmed, trim, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨⟨major, ck3⟩, piCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
          obtain ⟨piStep, majorIn⟩ := checker_pi_step ready.1 restIn piCall
          have all := ready.trans piStep
          cases major with
          | Err error => cases Result.ok_injective hcall; exact all
          | Ok triple =>
            obtain ⟨binder, majorTy, body⟩ := triple
            reduce_lets hcall
            obtain ⟨⟨head, args⟩, spine, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
            have phys := all.1.terms.terms
            obtain ⟨raw, atTy⟩ := phys.store.terms.decodes majorTy (majorIn binder majorTy body rfl).2.1
            obtain ⟨argsOK, headRead, argsRead⟩ := terms_spine_spec atTy spine
            obtain ⟨sc, deref, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
            unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at deref
            cases Result.ok_injective deref
            obtain ⟨view, read, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
            have cell := Layered.Terms.rawTermDenotes_cell headRead
            obtain ⟨node, atHead⟩ := cell
            have nodeView := view_node_cell read atHead
            cases view
            case Const majorName empty =>
              obtain ⟨packed, ls, levels, packedAt, readLevels, someLevels, rfl, isEmpty⟩ := nodeView
              obtain ⟨cls, readArgs, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              have argsEq : cls.data.val = ls := by
                by_cases noLevels : empty = true
                · simp only [noLevels] at readArgs
                  rw [isEmpty noLevels]
                  unfold smallvec.SmallVec.new at readArgs
                  cases Result.ok_injective readArgs
                  rfl
                · simp only [noLevels, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at readArgs
                  unfold scope_backend.Storage.const_universe_args at readArgs
                  simp only [lift, bind_ok] at readArgs
                  obtain ⟨packed', load, readArgs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok readArgs
                  have atHead := arenaCell_of_index (α := scope_backend.PackedNode) load
                  rw [cast_usize_val, packedAt] at atHead
                  cases atHead
                  exact const_universe_args_spec phys.store.terms.store.level_args
                    phys.store.terms.store.levelArgsBound readLevels readArgs
              obtain ⟨clsSlice, clsDeref, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              obtain ⟨argSlice, argDeref, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              obtain ⟨it, iterCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              have clsEq : clsSlice.val = UniverseArgs.toList levels := by
                unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at clsDeref
                cases Result.ok_injective clsDeref
                exact argsEq.trans (universeArgsOfList_toList someLevels).symm
              have argEq := args_deref argsOK argDeref
              have envEq := all.2.2
              have nameIn := all.1.names.tNames.nodes _ _ atHead
              have len := terms_prefix_lens hp.terms.terms phys all.2.1
              have levelLen := (terms_prefix_lens termPhys phys (inferStep.trans (telStep.trans piStep)).2.1).2
              have trimSubset : ∀ x ∈ trimmed.val, x ∈ pref.val := by
                unfold alloc.vec.Vec.truncate at trim
                cases Result.ok_injective trim
                intro x mem
                rw [alloc.vec.Vec.from_val] at mem
                exact List.mem_of_mem_take mem
              have appIn : RecursorAppWF ck3.en.t (arenaLen ck3.en.env.names)
                  ⟨d.name, alloc.vec.Vec.deref us, alloc.vec.Vec.deref trimmed, majorName, clsSlice, argSlice⟩ := by
                refine ⟨envEq.symm ▸ hd.2.1, nameIn, fun l mem => (levelsIn l (by simpa [alloc.vec.Vec.deref] using mem)).trans_le levelLen,
                  ?_, ?_, ?_⟩
                · intro l mem
                  exact phys.store.terms.levelsIn _ _ atHead l (by rwa [← clsEq])
                · intro x mem
                  have hit : x ∈ trimmed.val := by simpa [alloc.vec.Vec.deref] using mem
                  exact (prefixIn x (trimSubset x hit)).trans_le (piStep.termLen_le ready.1)
                · intro x mem
                  rw [argEq] at mem
                  obtain ⟨_, den⟩ := Layered.Check.forall₂_mem_left argsRead mem
                  exact rawTermDenotes_lt phys.store.terms.store den
              unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
                core.slice.Slice.iter at iterCall
              cases Result.ok_injective iterCall
              obtain ⟨out, run, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              have tail := recursorRulesLoopPhys rows _ _ ck3 out run all.1
                (envHandlesIn_mono_terms hp.terms.terms.store.terms.store phys.store.terms.store
                  hp.terms.terms.levels.mem phys.levels.mem hh all.2.1) appIn
                (by
                  intro rule mem
                  have hit : rule ∈ rules.val := by simpa [sliceRest, alloc.vec.Vec.deref, alloc.vec.Vec.val] using mem
                  have handles := hd.1.2
                  have names := hd.2.2.2
                  rw [kind] at handles names
                  exact ⟨(handles rule hit).trans_le len.1, envEq.symm ▸ names.2 rule hit⟩)
              cases out with
              | inl finish => cases Result.ok_injective hcall; exact all.trans tail
              | inr finish => cases Result.ok_injective hcall; exact all.trans tail
            all_goals
              obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
              cases Result.ok_injective hcall
              exact all
  · exact (fail_not_ok hcall).elim

private theorem generation_engine_new_verdicts {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {store : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ : Bool} {en : nbe.Engine} (base : nbe.Known × NativeVerdicts)
    (h : nbe.Engine.new t none ev ctx store params unsafe_ false = .ok en) :
    VerdictsFrom en.s store base := by
  obtain ⟨_, _, _, _, _, _, _, _, key, retain, empty, _⟩ := engine_new_fields h
  by_cases eq : store.verdict_known = en.known
  · exact VerdictsFrom.of_eq _ (retain eq) (key.trans eq.symm)
  · intro n hit
    rw [empty eq] at hit
    cases hit

private theorem generation_checker_with_safety_verdicts {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {store : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ : Bool} {ck : check.Checker} (base : nbe.Known × NativeVerdicts)
    (h : check.Checker.with_safety t ev ctx store params unsafe_ = .ok ck) :
    VerdictsFrom ck.en.s store base := by
  unfold check.Checker.with_safety at h
  obtain ⟨selected, select, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨engine, create, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  have source := generation_engine_new_verdicts base create
  have kept : VerdictsFrom selected store base := by
    unfold nbe.Store.new_local_context at select
    simp only [lift, bind_ok] at select
    iterate 2 obtain ⟨_, _, select⟩ := Leap.Refinement.Fixpoint.bind_eq_ok select
    cases Result.ok_injective select
    exact VerdictsFrom.of_eq _ rfl rfl
  exact source.trans kept

private theorem rule_checker_verdicts_from {inp out : parse.Input}
    {checks checks' : nbe.Store} {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : inductive.check_recursor_rules inp checks d = .ok (r, out, checks')) :
    VerdictsFrom checks' checks inp.base_verdicts := by
  unfold inductive.check_recursor_rules at run
  obtain ⟨_, _, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  obtain ⟨_, _, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  obtain ⟨⟨store, _⟩, select, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  iterate 3 obtain ⟨_, _, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  obtain ⟨ck, openChecker, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  obtain ⟨⟨_, endChecker⟩, checkedBody, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  obtain ⟨⟨_, _⟩, parts, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  cases Result.ok_injective run
  unfold check.Checker.into_parts nbe.Engine.into_parts at parts
  cases Result.ok_injective parts
  have selected := generation_checker_with_safety_verdicts inp.base_verdicts openChecker
  obtain ⟨verdicts, key⟩ := recursor_rules_preserve_types_verdict_fields checkedBody
  exact (VerdictsFrom.of_eq _ verdicts key).trans (selected.trans (stage_store_from select).2)

private theorem recursorCheckerPhys {rows : U32 → Option env.Decl} {s : parse.Input}
    {st : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (phys : RepPhysFailed s rows) (ctx : ContextNamesIn s.context s.env.names)
    (store : StorePhysOK st s.t.scope s.env.names)
    (paramsIn : ∀ p ∈ params.val, p.val < arenaLen s.env.names)
    (call : check.Checker.with_safety s.t s.env (alloc.sync.Arc.deref s.context) st params unsafe_ = .ok ck) :
    EnginePhysOK rows ck.en := by
  unfold check.Checker.with_safety at call
  obtain ⟨selected, localContext, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨en, opened, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective call
  have store' : StorePhysOK selected s.t.scope s.env.names := by
    unfold nbe.Store.new_local_context at localContext
    obtain ⟨_, _, localContext⟩ := Leap.Refinement.Fixpoint.bind_eq_ok localContext
    obtain ⟨_, _, localContext⟩ := Leap.Refinement.Fixpoint.bind_eq_ok localContext
    obtain ⟨_, _, localContext⟩ := Leap.Refinement.Fixpoint.bind_eq_ok localContext
    cases Result.ok_injective localContext
    exact ⟨⟨store.termsIn.1, store.termsIn.2⟩, ⟨store.names.lvlNames, store.names.valNames⟩⟩
  exact engine_new_phys_ok phys.terms phys.termNames phys.envRows phys.envNames phys.keys
    ctx store' paramsIn (fun _ impossible => by cases impossible) opened

/-- S6.8c `check_recursor_rules`: stages `checks` via `stage_store` (`inductive.rs:1986`) and
runs `recursor_rules_preserve_types_phys_frame` on one recursor, preserving `RepPhysFailed`,
`ArenasExtend`, `StorePhysOK`, and (when `HolderOK` holds on `checks` and `s.base_verdicts`)
`HolderOK` on `checks'`. -/
theorem check_recursor_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hctx : ContextNamesIn s.context s.env.names)
    (hd : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_recursor_rules s checks d = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  have provenance := rule_checker_verdicts_from hcall
  unfold inductive.check_recursor_rules at hcall
  obtain ⟨_, capture, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases Result.ok_injective capture
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨store, discarded⟩, select, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨t, cleared⟩, take, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases Layered.Session.mem_take_terms take
  obtain ⟨params, clone, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at clone
  cases Result.ok_injective clone
  obtain ⟨ck, openChecker, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨answer, finish⟩, checked, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨terms, finalStore⟩, parts, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold check.Checker.into_parts nbe.Engine.into_parts at parts
  cases Result.ok_injective parts
  cases Result.ok_injective hcall
  obtain ⟨selected, _, pick, storeShape⟩ := stage_store_fields select
  have selectedPhys := storePhysOK_for_context hstore pick
  have storePhys : StorePhysOK store s.t.scope s.env.names := by
    rw [storeShape]
    exact ⟨⟨selectedPhys.termsIn.1, selectedPhys.termsIn.2⟩, ⟨selectedPhys.names.lvlNames, selectedPhys.names.valNames⟩⟩
  have checkerPhys := recursorCheckerPhys hp hctx storePhys hd.2.2.1 openChecker
  obtain ⟨sameTerms, sameEnv, -⟩ := checker_with_safety_fields openChecker
  have envHandles : EnvHandlesIn ck.en.t rows := sameTerms.symm ▸ hp.envHandles
  have codeIn : DeclHandlesIn ck.en.t d ∧ DeclNamesIn (arenaLen ck.en.env.names) d := by
    simpa only [sameTerms, sameEnv] using hd
  obtain ⟨finalPhys, extended, envEq⟩ := recursor_rules_preserve_types_phys_frame checkerPhys envHandles codeIn checked
  have finalEnv := envEq.trans sameEnv
  have pre : TermsPrefix s.t finish.en.t := sameTerms ▸ extended
  have backing : TermsBackingKept s.t finish.en.t := sameTerms ▸ recursorRulesPreserveTypesBacking checked
  let out : parse.Input := { s with t := finish.en.t }
  have envBacking : EnvBackingKept s.env out.env :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have fresh : out.t.scope.hints.packed = none ∧ out.t.scope.base_len = 0#usize := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, packed, base, _, _, _, _⟩ := backing
    exact ⟨packed.trans hp.freshBase.1, base.trans hp.freshBase.2⟩
  have hphys : RepPhysFailed out rows := by
    refine ⟨hp.envRows, hp.keys, finalPhys.terms.terms, finalEnv ▸ finalPhys.names.tNames,
      hp.envNames, ?_, hp.quotValid, InputUnpacked.of_backing hp.unpacked envBacking backing, fresh,
      hp.compactNone, Unleased.of_backing hp.unleased envBacking backing, hp.depsTail, backing.hintBasesUnpacked hp.hintBasesUnpacked⟩
    exact envHandlesIn_mono_terms hp.terms.store.terms.store finalPhys.terms.terms.store.terms.store
      hp.terms.levels.mem finalPhys.terms.terms.levels.mem hp.envHandles pre
  have grow := arenasExtend_of_prefix_wf hp hphys pre
    (show NamesPrefix s.env out.env from NamesPrefix.refl _)
  have st : StorePhysOK finish.en.s out.t.scope out.env.names :=
    ⟨finalPhys.terms.storeTerms, finalEnv ▸ finalPhys.names.storeNames⟩
  refine ⟨grow, rfl, hphys, st, ?_⟩
  intro hold base
  exact HolderOK.of_provenance hold base provenance grow.2.2.1 grow.2.2.2.1
    (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _)

private theorem computationRulesLoopPhys (rows : U32 → Option env.Decl) :
    ∀ (it : core.slice.iter.Iter env.Decl) (s : parse.Input) (checks : nbe.Store) out,
      inductive.check_computation_rules_loop it s checks = .ok out →
      RepPhysFailed s rows → ContextNamesIn s.context s.env.names →
      (∀ d ∈ sliceRest it, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d) →
      StorePhysOK checks s.t.scope s.env.names →
      ArenasExtend s out.2.1 ∧ out.2.1.env = s.env ∧ RepPhysFailed out.2.1 rows ∧
        StorePhysOK out.2.2 out.2.1.t.scope out.2.1.env.names ∧
        (HolderOK s.t s.env checks.verdict_known checks.native →
          HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
          HolderOK out.2.1.t out.2.1.env out.2.2.verdict_known out.2.2.native) := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih it s checks out call phys ctx decls store
  obtain ⟨⟨item, it'⟩, iter, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨ArenasExtend.refl _, rfl, phys, store, fun hold _ => hold⟩
  | some d =>
    have mem : d ∈ sliceRest it := List.mem_of_mem_head? head.symm
    obtain ⟨⟨answer, mid, middleStore⟩, checked, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨grow, sameEnv, midPhys, midStore, midHolder⟩ :=
      check_recursor_rules_phys_frame phys ctx (decls d mem) store checked
    cases answer with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨grow, sameEnv, midPhys, midStore, midHolder⟩
    | Ok value =>
      have tailDecls : ∀ d ∈ sliceRest it',
          DeclHandlesIn mid.t d ∧ DeclNamesIn (arenaLen mid.env.names) d := by
        intro d member
        obtain ⟨handles, names⟩ := decls d (sliceRest_tail_mem tail member)
        exact ⟨declHandlesIn_of_prefix handles phys.terms midPhys.terms grow.1, sameEnv.symm ▸ names⟩
      have ctxMid : ContextNamesIn mid.context mid.env.names := by
        rw [check_recursor_rules_frame checked]
        exact ctx
      obtain ⟨finalGrow, finalEnv, finalPhys, finalStore, finalHolder⟩ :=
        ih it' mid middleStore out call midPhys ctxMid tailDecls midStore
      have baseEq : mid.base_verdicts = s.base_verdicts := by rw [check_recursor_rules_frame checked]
      refine ⟨Layered.Sim.ArenasExtend.trans grow finalGrow, finalEnv.trans sameEnv, finalPhys, finalStore, ?_⟩
      intro hold base
      apply finalHolder (midHolder hold base)
      rw [sameEnv, baseEq]
      exact HolderOK.grow base grow.2.2.1 grow.2.2.2.1 (IndexExtends.refl _) (IndexExtends.refl _)
        (rowsKept_refl _)

/-- S6.8 `check_computation_rules`: iterates `check_recursor_rules_phys_frame` across every
recursor in `recs`, preserving `RepPhysFailed`, `ArenasExtend`, `StorePhysOK`, and `HolderOK`. -/
theorem check_computation_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hctx : ContextNamesIn s.context s.env.names)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_computation_rules s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  unfold inductive.check_computation_rules at hcall
  obtain ⟨it, start, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at start
  cases Result.ok_injective start
  exact computationRulesLoopPhys rows _ s checks (r, s', checks') hcall hp hctx
    (by simpa [sliceRest] using hrecs) hstore

section

open Leap.Refinement.Fixpoint

private theorem replaceDeclsFlat {inp inp' : parse.Input} {d : env.Decl}
    (h : inductive.replace inp d = Result.ok inp') (flat : inp.env.decls.flat = none) :
    inp'.env.decls.flat = none := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨evOut, put, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.put at put
  split at put
  · obtain ⟨⟨map, back⟩, take, put⟩ := bind_eq_ok put
    obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨map', insert, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    obtain ⟨hm, restored, -⟩ := decls_mut_back take map'
    rw [restored, map_insert_flat insert, hm]
    exact flat
  · obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨⟨map, back⟩, take, put⟩ := bind_eq_ok put
    obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨map', insert, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    obtain ⟨hm, restored, -⟩ := decls_mut_back take map'
    rw [restored, map_insert_flat insert, hm]
    exact flat

/-- A row replacement keeps the term and name arenas and the physical bounds on their uses. -/
private theorem replacePhys {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hp : RepPhysFailed inp rows)
    (hd : DeclHandlesIn inp.t d) (hn : DeclNamesIn (arenaLen inp.env.names) d)
    (hq : ∀ str, d.kind ≠ .Quot str)
    (hrep : inductive.replace inp d = Result.ok inp') :
    RepPhysFailed inp' (Function.update rows d.name (some d)) ∧ inp'.t = inp.t ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_keys = inp.env.name_keys := by
  obtain ⟨envRows, names, nameMap, nameKeys, intern, terms⟩ := replace_rows hp.envRows hrep
  obtain ⟨holders, ledger, undo, compact⟩ := replace_env_fields hrep
  have deps : inp'.dependencies = inp.dependencies := by
    have h := hrep
    unfold inductive.replace at h
    simp only [lift, alloc.sync.Arc.new, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  refine ⟨⟨envRows, Layered.Session.NameKeysOK.congr_names hp.keys names nameMap nameKeys intern, terms.symm ▸ hp.terms, ?_, ?_, ?_, ?_, ?_,
    terms.symm ▸ hp.freshBase, compact.symm ▸ hp.compactNone, ?_, deps.symm ▸ hp.depsTail,
    terms.symm ▸ hp.hintBasesUnpacked⟩, terms, names, nameKeys⟩
  · rw [terms, names]
    exact hp.termNames
  · rw [names]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hn
    · rw [Function.update_of_ne atNew] at hit
      exact hp.envNames n raw hit
  · rw [terms]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hd
    · rw [Function.update_of_ne atNew] at hit
      exact hp.envHandles n raw hit
  · intro n raw str hit kind
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact (hq str kind).elim
    · rw [Function.update_of_ne atNew] at hit
      exact hp.quotValid n raw str hit kind
  · have unpacked := hp.unpacked
    unfold InputUnpacked at unpacked ⊢
    simp only [terms, names, nameKeys, nameMap, intern]
    obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ := unpacked
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, replaceDeclsFlat hrep n⟩
  · simpa only [Unleased, terms, names, nameKeys, holders, ledger, undo] using hp.unleased

private theorem installRulesLoopFrame :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
      inductive.install_rules_loop iter inp = Result.ok out →
      ∀ rows, RepPhysFailed inp rows →
      (∀ d ∈ sliceRest iter, DeclHandlesIn inp.t d ∧ DeclNamesIn (arenaLen inp.env.names) d ∧
        ∀ str, d.kind ≠ .Quot str) →
      ∃ rows', ArenasExtend inp out ∧ out.t = inp.t ∧ RepPhysFailed out rows' ∧
        ∀ n d, rows n = some d → n ∉ (sliceRest iter).map (·.name) → rows' n = some d := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out run rows hp hrows
  obtain ⟨⟨o, next⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest step
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rows, ArenasExtend.refl inp, rfl, hp, fun _ _ hit _ => hit⟩
  | some d =>
    have remaining : sliceRest iter = d :: sliceRest next := by
      cases hrest : sliceRest iter with
      | nil => simp [hrest] at head
      | cons x xs =>
        rw [hrest] at head tail
        cases Option.some.inj head
        exact congrArg (List.cons d) tail.symm
    obtain ⟨clone, copied, run⟩ := bind_eq_ok run
    have eq := decl_clone_eq copied
    subst clone
    obtain ⟨inp1, replaced, run⟩ := bind_eq_ok run
    obtain ⟨hd, hn, hq⟩ := hrows d (by simp [remaining])
    obtain ⟨hp1, terms1, names1, keys1⟩ := replacePhys hp hd hn hq replaced
    have hx : ArenasExtend inp inp1 := arenasExtend_of_prefix_wf hp hp1
      (terms1.symm ▸ Check.TermsPrefix.refl inp.t) ⟨by rw [names1],
        by rw [keys1]⟩
    obtain ⟨rows', tailExtends, termsOut, physOut, keepsRows⟩ := ih next inp1 out run _ hp1 (by
      intro row mem
      rw [terms1, names1]
      exact hrows row (remaining.symm ▸ List.mem_cons_of_mem _ mem))
    refine ⟨rows', hx.trans tailExtends, termsOut.trans terms1, physOut, fun n raw hit fresh => ?_⟩
    simp only [remaining, List.map_cons, List.mem_cons, not_or] at fresh
    apply keepsRows n raw _ fresh.2
    rw [Function.update_of_ne fresh.1]
    exact hit

/-- S6.9 `install_rules`: replaces rule-free recursor rows by rule-bearing `recs` and resets
`checks` keeping native verdicts, preserving `RepPhysFailed` and `ArenasExtend`.

Route: `replace_rows` in the loop, then the physical and store-reset fields. -/
theorem install_rules_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl} {recs : Slice env.Decl}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d ∧
      ∀ str, d.kind ≠ .Quot str)
    (hcall : inductive.install_rules s checks recs = .ok (s', checks')) :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ recs.val.map (·.«name») → rows' n = some d) ∧
      StorePhysOK checks' s'.t.scope s'.env.names ∧
      checks'.native = checks.native ∧ checks'.verdict_known = checks.verdict_known := by
  unfold inductive.install_rules at hcall
  peel hcall as ⟨iter, hiter⟩
  peel hcall as ⟨out, run⟩
  peel hcall as ⟨store, reset⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨rows', hx, terms, phys, kept⟩ := installRulesLoopFrame _ _ _ run rows hp
    (fun d hd => hrecs d (by simpa [sliceRest] using hd))
  obtain ⟨fresh, _, eq⟩ := (reset_keeping_verdicts_spec reset).1
  exact ⟨rows', hx, terms, phys, fun n d hit keep => kept n d hit (by simpa [sliceRest] using keep),
    storePhysOK_reset_keeping_verdicts reset, by rw [eq], by rw [eq]⟩

end

/-! ### §2.2 N1–N3: Nested discovery, group order, auxiliary generation, and restoration -/

/-- `copy_levels`: substitutes universe parameter handles `ps ↦ ls` in `e`, preserving
`TermsPhysOK`, `TermsPrefix`, and the bound on a successful result handle. -/
theorem copy_levels_phys_frame {t t' : term.Terms} {e : U32} {ps ls : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hls : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (hcall : inductive.copy_levels t e ps ls = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧
    ∀ e', r = .Ok e' → e'.val < termLen t'.scope := by
  cases r with
  | Err _ =>
    unfold inductive.copy_levels at hcall
    simp only [letFun] at hcall
    split at hcall
    · obtain ⟨_, _, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      cases Result.ok_injective finish
      exact ⟨ht, Layered.Check.TermsPrefix.refl t, fun _ impossible => by cases impossible⟩
    · obtain ⟨_, _, emptyRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
      split at emptyRun
      · cases Result.ok_injective emptyRun
      · obtain ⟨_, _, copyRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok emptyRun
        obtain ⟨_, _, memoRun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok copyRun
        obtain ⟨⟨_, _, _, _⟩, _, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok memoRun
        cases Result.ok_injective finish
  | Ok v =>
    have source : RawScoped t.scope e (fun _ => True) := by
      obtain ⟨raw, read⟩ := ht.store.terms.decodes e he
      exact ⟨raw, read, fun _ _ => trivial⟩
    obtain ⟨grow, resultScope⟩ :=
      copyLevelsScoped (F := fun _ => True) ht.store ht.levels ht.inst hls source hcall
    obtain ⟨store', levels', inst', terms, levels⟩ := grow ht.store ht.levels ht.inst
    have extendsTerms : TermsPrefix t t' :=
      ⟨arenaVals_prefix_of_extends ht.store.terms.store.packed store'.terms.store.packed terms.packed,
       arenaVals_prefix_of_extends ht.store.terms.store.extra store'.terms.store.extra terms.extra,
       arenaVals_prefix_of_extends ht.store.terms.store.level_args store'.terms.store.level_args
         terms.level_args,
       arenaVals_prefix_of_extends ht.store.terms.store.wide_masks store'.terms.store.wide_masks
         terms.wide_masks,
       arenaVals_prefix_of_extends ht.store.terms.store.nats store'.terms.store.nats terms.nats,
       arenaVals_prefix_of_extends ht.store.terms.store.strs store'.terms.store.strs terms.strs,
       arenaVals_prefix_of_extends ht.levels.mem levels'.mem levels⟩
    refine ⟨⟨store', levels', inst'⟩, extendsTerms, fun v' same => ?_⟩
    cases same
    obtain ⟨_, read, _⟩ := resultScope
    exact rawTermDenotes_lt store'.terms.store read

section

open Leap.Refinement.Fixpoint

/-- Every mapping key is the name of a distinct auxiliary former in the expanded block. -/
private def NestedMappingOK (nst : inductive.Nested) : Prop :=
  (nst.mapping.val.map Prod.fst).Nodup ∧
    ∀ p ∈ nst.mapping.val, ∃ i ∈ nst.inds.val, i.d.name = p.1

/-- m3-inductive §2.2 N1: discovery starts with an empty auxiliary registry. -/
private theorem nested_new_mapping {s s' : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {nst : inductive.Nested}
    (h : inductive.Nested.new s checks inds ctors = .ok (.Ok nst, s', checks')) :
    nst.local_names = none ∧ NestedMappingOK nst := by
  unfold inductive.Nested.new inductive.Nested.new_inner at h
  iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  iterate 4 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨params, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases params with
  | Err err => cases Result.ok_injective h
  | Ok params =>
    iterate 6 obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    simp [NestedMappingOK, alloc.vec.Vec.new]

/-- The non-template name allocator skips every former already in the expanded block. -/
private theorem auxiliary_name_loop_mapping (j : U32) :
    ∀ (self : inductive.Nested) (inp : parse.Input)
      (out : inductive.Nested × parse.Input × U32),
      inductive.Nested.auxiliary_name_loop self inp j = .ok out →
      out.1 = { self with next := out.1.next } ∧
        ∀ i ∈ self.inds.val, i.d.name ≠ out.2.2 := by
  partial_induct inductive.Nested.auxiliary_name_loop
  intro loop ih self inp out run
  dsimp only at run
  iterate 10 obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨taken, _, run⟩ := bind_eq_ok run
  cases taken
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨it, hit, run⟩ := bind_eq_ok run
    obtain ⟨⟨occurs, it'⟩, hoccurs, run⟩ := bind_eq_ok run
    cases occurs
    · cases Result.ok_injective run
      refine ⟨rfl, ?_⟩
      unfold core.slice.Slice.iter at hit
      cases Result.ok_injective hit
      intro i hi
      have hall := any_false (Q := fun ind : inductive.Ind => ind.d.name ≠ _) slice_pops
        (fun ind b n' test => by
          change Result.ok (decide (ind.d.name = _), _) = .ok (b, n') at test
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective test)
          exact ⟨rfl, fun no => of_decide_eq_false no⟩) _ _ _ hoccurs rfl
      exact hall i (by simpa [sliceRest, alloc.vec.Vec.deref, Slice.from_val] using hi)
    · obtain ⟨fields, fresh⟩ := ih _ _ _ run
      exact ⟨fields, fresh⟩
  · simp only [↓reduceIte] at run
    obtain ⟨fields, fresh⟩ := ih _ _ _ run
    exact ⟨fields, fresh⟩

private theorem fresh_local_name_none {self out : inductive.Nested} {len : Usize} {r}
    (hnone : self.local_names = none)
    (h : inductive.Nested.fresh_local_name self len = .ok (r, out)) :
    r = .Ok none ∧ out = self := by
  unfold inductive.Nested.fresh_local_name core.option.Option.as_mut at h
  simp only [hnone, bind_ok] at h
  have eq : { self with local_names := none } = self := by cases self; simp_all
  change Result.ok (.Ok none, { self with local_names := none }) = .ok (r, out) at h
  rw [eq] at h
  exact Prod.mk.inj (Result.ok_injective h).symm

private theorem auxiliary_name_mapping {self out : inductive.Nested} {inp inp' : parse.Input} {j aux : U32}
    (hnone : self.local_names = none)
    (h : inductive.Nested.auxiliary_name self inp j = .ok (.Ok aux, out, inp')) :
    out = { self with next := out.next } ∧
      ∀ i ∈ self.inds.val, i.d.name ≠ aux := by
  unfold inductive.Nested.auxiliary_name at h
  iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, mid⟩, fresh, h⟩ := bind_eq_ok h
  obtain ⟨verdict, same⟩ := fresh_local_name_none hnone fresh
  rw [verdict, same] at h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact auxiliary_name_loop_mapping j _ _ _ run

private theorem add_auxiliary_ctor_mapping_fields {self out : inductive.Nested} {inp inp' : parse.Input}
    {j aux cn : U32} {idx : Usize} {us params : Slice U32} {slot : U32}
    (hnone : self.local_names = none)
    (h : inductive.Nested.add_auxiliary_ctor self inp j aux idx cn us params =
      .ok (.Ok slot, out, inp')) :
    out.mapping = self.mapping ∧ out.inds = self.inds ∧ out.local_names = none := by
  unfold inductive.Nested.add_auxiliary_ctor at h
  obtain ⟨entry, _, h⟩ := bind_eq_ok h
  cases entry with
  | Err err => cases Result.ok_injective h
  | Ok d =>
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, scratch⟩, fresh, h⟩ := bind_eq_ok h
    obtain ⟨eq, same⟩ := fresh_local_name_none hnone fresh
    subst r
    subst scratch
    unwind h
    all_goals first
      | (cases Result.ok_injective h; exact ⟨rfl, rfl, hnone⟩)
      | (cases Result.ok_injective h)

private theorem add_auxiliary_loop_mapping_fields (us params : Slice U32) (j aux : U32) :
    ∀ it (self : inductive.Nested) inp cs out,
      self.local_names = none →
      inductive.Nested.add_auxiliary_loop us params it self inp j aux cs = .ok out →
      match out with
      | .inl out => out.1.mapping = self.mapping ∧ out.1.inds = self.inds ∧ out.1.local_names = none
      | .inr out => ∀ n, out.1 ≠ .Ok n := by
  partial_induct inductive.Nested.add_auxiliary_loop
  intro loop ih it self inp cs out hnone run
  obtain ⟨⟨o, it'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl, rfl, hnone⟩
  | some p =>
    obtain ⟨idx, cn⟩ := p
    obtain ⟨⟨verdict, mid, sin⟩, ctorRun, run⟩ := bind_eq_ok run
    cases verdict with
    | Err e =>
      cases Result.ok_injective run
      intro _ impossible
      cases impossible
    | Ok slot =>
      obtain ⟨cs', _, run⟩ := bind_eq_ok run
      obtain ⟨hm, hi, hl⟩ := add_auxiliary_ctor_mapping_fields hnone ctorRun
      have step := ih _ _ _ _ _ hl run
      cases out with
      | inl out => exact ⟨step.1.trans hm, step.2.1.trans hi, step.2.2⟩
      | inr out => exact step

private theorem add_auxiliary_mapping {self out : inductive.Nested} {inp inp' : parse.Input}
    {j aux : U32} {us params : Slice U32}
    (hnone : self.local_names = none) (hmap : NestedMappingOK self)
    (h : inductive.Nested.add_auxiliary self inp j us params = .ok (.Ok aux, out, inp')) :
    out.local_names = none ∧ NestedMappingOK out := by
  unfold inductive.Nested.add_auxiliary at h
  obtain ⟨entry, _, h⟩ := bind_eq_ok h
  cases entry with
  | Err err => cases Result.ok_injective h
  | Ok d =>
    obtain ⟨row, _, h⟩ := bind_eq_ok h
    cases hk : row.kind <;> rw [hk] at h
    all_goals try (obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h)
    obtain ⟨⟨vr, ns, sin⟩, hname, h⟩ := bind_eq_ok h
    cases vr with
    | Err err => cases Result.ok_injective h
    | Ok nm =>
      obtain ⟨hshape, fresh⟩ := auxiliary_name_mapping hnone hname
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨occ, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨mapping, push, h⟩ := bind_eq_ok h
      obtain ⟨⟨copy, _⟩, _, h⟩ := bind_eq_ok h
      cases copy with
      | Err err => cases Result.ok_injective h
      | Ok copied =>
        obtain ⟨⟨instantiate, _⟩, _, h⟩ := bind_eq_ok h
        cases instantiate with
        | Err err => cases Result.ok_injective h
        | Ok applied =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨auxResult, loop, h⟩ := bind_eq_ok h
          have hnone' : ({ ns with mapping } : inductive.Nested).local_names = none := by rw [hshape]; exact hnone
          have frames := add_auxiliary_loop_mapping_fields _ _ _ _ _ _ _ _ _ hnone' loop
          cases auxResult with
          | inr failed =>
            have eq := congrArg Prod.fst (Result.ok_injective h)
            exact (frames aux eq).elim
          | inl success =>
            obtain ⟨mid, step, cs⟩ := success
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨inds, indsPush, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            obtain ⟨mapEq, indsEq, localNone⟩ := frames
            refine ⟨localNone, ?_⟩
            unfold NestedMappingOK
            dsimp only at mapEq indsEq ⊢
            have mappingEq : mapping.val = self.mapping.val ++ [(aux, occ)] := by
              rw [Layered.Nbe.vec_push push, hshape]
            rw [mapEq, mappingEq, Layered.Nbe.vec_push indsPush, indsEq, hshape]
            refine ⟨?_, ?_⟩
            · rw [List.map_append, List.nodup_append]
              refine ⟨hmap.1, by simp, ?_⟩
              intro a ha b hb kab
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
              obtain ⟨i, hi, he⟩ := hmap.2 p hp
              exact fresh i hi (he.trans (kab.trans hb))
            · intro p hp
              rcases List.mem_append.mp hp with hp | hp
              · obtain ⟨i, hi, hn⟩ := hmap.2 p hp
                exact ⟨i, List.mem_append_left _ hi, hn⟩
              · cases List.mem_singleton.mp hp
                exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

private theorem replace_uncached_loop_mapping (e f n : U32) (empty : Bool) (np : Usize)
    (f1 n1 : U32) (empty1 : Bool) (np1 : Usize) (args : small_args.Arguments)
    (d : alloc.sync.Arc env.Decl) (all : alloc.vec.Vec U32) (i : U32) (v : alloc.vec.Vec U32)
    (i1 : U32) (i2 i3 : Usize) (v1 : alloc.vec.Vec U32) (b b1 : Bool) (i4 : Usize)
    (i5 i6 : U32) (b2 b3 : Bool) (o : Option (alloc.sync.Arc env.Identity))
    (us : smallvec.SmallVec (Array U32 4#usize) U32) (nested : U32) :
    ∀ (self : inductive.Nested) (inp : parse.Input) (result : Option U32) (atIndex : Usize)
      (out : inductive.Nested) (inp' : parse.Input) (term : U32),
      self.local_names = none → NestedMappingOK self →
      inductive.Nested.replace_uncached_loop self inp e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result atIndex = .ok (.Ok term, out, inp') →
      out.local_names = none ∧ NestedMappingOK out := by
  partial_induct inductive.Nested.replace_uncached_loop
  intro loop ih self inp result atIndex out inp' term hnone hmap run
  obtain ⟨branch, hbranch, run⟩ := bind_eq_ok run
  by_cases hb : atIndex < alloc.vec.Vec.len all
  · simp only [hb, ↓reduceIte] at hbranch
    iterate 4 obtain ⟨_, _, hbranch⟩ := bind_eq_ok hbranch
    obtain ⟨⟨verdict, mid, sin⟩, haux, hbranch⟩ := bind_eq_ok hbranch
    cases verdict with
    | Err err =>
      cases Result.ok_injective hbranch
      cases Result.ok_injective run
    | Ok aux =>
      obtain ⟨localNone, mapped⟩ := add_auxiliary_mapping hnone hmap haux
      obtain ⟨⟨next, sin', nextRes⟩, hnext, hbranch⟩ := bind_eq_ok hbranch
      have hnext' : next = mid := by
        split at hnext
        · iterate 4 obtain ⟨_, _, hnext⟩ := bind_eq_ok hnext
          obtain ⟨⟨_, _⟩, _, hnext⟩ := bind_eq_ok hnext
          exact (congrArg Prod.fst (Result.ok_injective hnext)).symm
        · exact (congrArg Prod.fst (Result.ok_injective hnext)).symm
      subst next
      obtain ⟨_, _, hbranch⟩ := bind_eq_ok hbranch
      cases Result.ok_injective hbranch
      exact ih _ _ _ _ _ _ _ localNone mapped run
  · simp only [hb, ↓reduceIte] at hbranch
    obtain ⟨_, _, hbranch⟩ := bind_eq_ok hbranch
    cases Result.ok_injective hbranch
    cases Result.ok_injective run
    exact ⟨hnone, hmap⟩

private theorem replace_uncached_mapping {self : inductive.Nested} {input : parse.Input}
    {e f n : U32} {empty : Bool} {np : Usize} {f1 n1 : U32} {empty1 : Bool} {np1 : Usize}
    {args : small_args.Arguments} {d : alloc.sync.Arc env.Decl} {all : alloc.vec.Vec U32} {i : U32}
    {v : alloc.vec.Vec U32} {i1 : U32} {i2 i3 : Usize} {v1 : alloc.vec.Vec U32} {b b1 : Bool} {i4 : Usize}
    {i5 i6 : U32} {b2 b3 : Bool} {o : Option (alloc.sync.Arc env.Identity)}
    {us : smallvec.SmallVec (Array U32 4#usize) U32} {nested : U32} {result : Option U32} {atIndex : Usize}
    {out : inductive.Nested} {inp' : parse.Input} {term : U32}
    (h : inductive.Nested.replace_uncached_loop self input e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
        b b1 i4 i5 i6 b2 b3 o us nested result atIndex = Result.ok (.Ok term, out, inp'))
    (prev : self.local_names = none ∧ NestedMappingOK self) :
    out.local_names = none ∧ NestedMappingOK out :=
  replace_uncached_loop_mapping e f n empty np f1 n1 empty1 np1 args d all i v i1 i2 i3 v1
    b b1 i4 i5 i6 b2 b3 o us nested self input result atIndex out inp' term prev.1 prev.2 h

private abbrev NestedMappingInvariant (nst : inductive.Nested) : Prop :=
  nst.local_names = none ∧ NestedMappingOK nst

private def ReplacePreservesMapping
    (f : inductive.Nested → parse.Input → U32 → Result
      (core.result.Result U32 (error_ast.Error error.Diagnostic) × inductive.Nested × parse.Input)) : Prop :=
  ∀ ns inp term value out inp', f ns inp term = .ok (.Ok value, out, inp') →
    NestedMappingInvariant ns → NestedMappingInvariant out

private theorem nested_replace_mapping : ReplacePreservesMapping inductive.Nested.replace := by
  refine inductive.Nested.replace.fixpoint_induct ReplacePreservesMapping ReplacePreservesMapping
    (by unfold ReplacePreservesMapping; admissible_call_eq_ok)
    (by unfold ReplacePreservesMapping; admissible_call_eq_ok) ?_ ?_
  · intro uncached ih ns inp term value out inp' run previous
    unfold ReplacePreservesMapping at ih
    obtain ⟨entry, _, run⟩ := bind_eq_ok run
    cases entry with
    | some e =>
      cases Result.ok_injective run
      exact previous
    | none =>
      obtain ⟨⟨verdict, mid, sin⟩, step, run⟩ := bind_eq_ok run
      cases verdict with
      | Err e => cases Result.ok_injective run
      | Ok v =>
        have mapped := ih ns inp term v mid sin step previous
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact mapped
  · intro replace ih ns inp term value out inp' run previous
    unfold ReplacePreservesMapping at ih
    unwind run
    all_goals first
      | exact False.elim (vis_not_ok run)
      | exact replace_uncached_mapping run (by exact previous)
      | (cases Result.ok_injective run; all_goals first | exact previous | solve_by_elim (intro := false) (maxDepth := 14))

private theorem nested_replace_ctors_loop_mapping :
    ∀ (self : inductive.Nested) (input : parse.Input) (idx : Usize)
      (out : inductive.Nested) (inp' : parse.Input),
      inductive.Nested.replace_ctors_loop self input idx = .ok (.Ok (), out, inp') →
      NestedMappingInvariant self → NestedMappingInvariant out := by
  partial_induct inductive.Nested.replace_ctors_loop
  intro loop ih self inp idx out inp' run previous
  dsimp only at run
  split at run
  · iterate 3 obtain ⟨_, _, run⟩ := bind_eq_ok run
    split at run
    · obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
    · obtain ⟨⟨inst, sin⟩, _, run⟩ := bind_eq_ok run
      cases inst with
      | Err e => cases Result.ok_injective run
      | Ok body =>
        obtain ⟨⟨replaced, mid, sin'⟩, step, run⟩ := bind_eq_ok run
        cases replaced with
        | Err e => cases Result.ok_injective run
        | Ok value =>
          have mapped := nested_replace_mapping self sin body value mid sin' step previous
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          exact ih _ _ _ _ _ run mapped
  · cases Result.ok_injective run
    exact previous

/-- m3-inductive §2.2 N1: the successful constructor pass preserves distinct auxiliary keys. -/
private theorem nested_replace_ctors_mapping {self out : inductive.Nested} {input inp' : parse.Input}
    (previous : NestedMappingInvariant self)
    (h : inductive.Nested.replace_ctors self input = .ok (.Ok (), out, inp')) :
    NestedMappingInvariant out :=
  nested_replace_ctors_loop_mapping _ _ _ _ _ h previous

/-- m3-inductive §2.2 N1: a completed discovery run has distinct auxiliary mapping keys. -/
theorem nested_discovery_mapping_distinct {s mid out : parse.Input}
    {checks checks' : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {start nst : inductive.Nested}
    (hnew : inductive.Nested.new s checks inds ctors = .ok (.Ok start, mid, checks'))
    (hreplace : inductive.Nested.replace_ctors start mid = .ok (.Ok (), nst, out)) :
    (nst.mapping.val.map Prod.fst).Nodup :=
  (nested_replace_ctors_mapping (nested_new_mapping hnew) hreplace).2.1

end

/-- N1.1 `Nested.new`: opens the block's global parameter locals, preserving `RepPhysFailed`,
`ArenasExtend`, `s'.env = s.env`, and establishing `NestedWF` on `.Ok`. -/
theorem nested_new_sim {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.new s checks inds ctors = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) ∧
    ∀ nst, r = .Ok nst → NestedWF nst s' := by
  sorry

/-- N1.2a `Nested.add_auxiliary_ctor` (non-template `local_names = none`): instantiates one
container constructor's parameters/levels and pushes the specialized auxiliary constructor,
preserving `RepPhysFailed` and `NestedWF`. -/
theorem nested_add_auxiliary_ctor_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j aux cn : U32} {idx : Usize} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (haux : aux.val < arenaLen s.env.names)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary_ctor nst s j aux idx cn us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ an, r = .Ok an → an.val < arenaLen s'.env.names := by
  sorry

/-- N1.2b `Nested.replace_uncached` (non-template `local_names = none`): top-down nested
occurrence rewriter (hits outer container first, calls `add_auxiliary` on new occurrences),
preserving `ArenasExtend`, `RepPhysFailed`, and `NestedWF`. -/
theorem nested_replace_uncached_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.replace_uncached nst s e = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N1.2 `Nested.add_auxiliary` (non-template `local_names = none`): specializes one container
inductive family via `nested_add_auxiliary_ctor_sim` and appends `(aux, nested)` to `mapping`. -/
theorem nested_add_auxiliary_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary nst s j us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ aux, r = .Ok aux → aux.val < arenaLen s'.env.names := by
  sorry

/-- N1.3 `Nested.replace_ctors` (non-template `local_names = none`): top-down discovery loop
(`ReplaceQueueAt`) replacing nested container applications with auxiliary formers and never
rewriting `Node.Proj` owners (`no_priv_in_proj_owner`). -/
theorem nested_replace_ctors_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.replace_ctors nst s = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' := by
  sorry

/-- N2.1 `Nested.group_order`: read-only Kahn topological sort over ordinary nested groups,
refusing own-prefix parameter applications and inter-group cycles (`GroupOrderOK`). -/
theorem nested_group_order_sim {nst : inductive.Nested} {s : parse.Input}
    {rows : U32 → Option env.Decl} {order : alloc.vec.Vec Usize}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.group_order nst s = .ok (.Ok order)) :
    order.val.Nodup ∧ ∀ g ∈ order.val, g.val < nst.groups.val.length := by
  sorry

private theorem recursorNameStep {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {parent n : U32} {part : Str}
    (phys : RepPhysFailed s rows) (parentBound : parent.val < arenaLen s.env.names)
    (utf8 : ∃ str, strToUTF8? part = some str)
    (call : env.Environment.str_name s.env parent part = .ok (n, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepPhysFailed { s with env := ev } rows ∧
      arenaLen s.env.names ≤ arenaLen ev.names ∧ n.val < arenaLen ev.names := by
  obtain ⟨keysOK, names, keys, _, nameBound, _⟩ :=
    str_name_keys phys.keys phys.compactNone parentBound utf8 call
  obtain ⟨_, _, _, _, _, _, _, shape, cache, backing⟩ := str_name_frame phys.compactNone call
  have decls : DeclsKept s.env ev := ⟨by rw [shape], by rw [shape]; exact cache⟩
  have termBacking : Layered.Stateful.TermsBackingKept s.t s.t := by simp [Layered.Stateful.TermsBackingKept]
  have namePrefix : NamesPrefix s.env ev :=
    ⟨arenaVals_prefix_of_extends phys.keys.tables.1 keysOK.tables.1 names,
      arenaVals_prefix_of_extends phys.keys.tables.2.1 keysOK.tables.2.1 keys⟩
  have next : RepPhysFailed { s with env := ev } rows :=
    ⟨phys.envRows.kept decls, keysOK, phys.terms,
      termNamesIn_mono_names phys.keys.tables.1 keysOK.tables.1 phys.termNames namePrefix,
      envNamesIn_mono_names phys.keys.tables.1 keysOK.tables.1 phys.envNames namePrefix,
      phys.envHandles, phys.quotValid, Layered.Stateful.InputUnpacked.of_backing phys.unpacked backing termBacking,
      phys.freshBase, backing.2.2.2.2.2.2.2.2.2.1.trans phys.compactNone,
      phys.unleased.of_backing backing termBacking, phys.depsTail, phys.hintBasesUnpacked⟩
  exact ⟨arenasExtend_of_prefix_wf phys next (Layered.Check.TermsPrefix.refl s.t) namePrefix,
    next, arenaLen_le_of_extends phys.keys.tables.1 keysOK.tables.1 names, nameBound⟩

private theorem nestedRecNamesPhysLoop (inds : Slice inductive.Ind) (nst : inductive.Nested)
    (rows : U32 → Option env.Decl) :
    ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind))
      (s : parse.Input) (names : alloc.vec.Vec U32) (map : alloc.vec.Vec (U32 × U32)) out,
      inductive.Nested.recursor_names_loop inds it nst s names map = .ok out →
      RepPhysFailed s rows →
      (∀ i ∈ inds.val, i.d.name.val < arenaLen s.env.names) →
      (∀ i ∈ it.iter.slice.val, i.d.name.val < arenaLen s.env.names) →
      (∀ n ∈ names.val, n.val < arenaLen s.env.names) →
      (∀ p ∈ map.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names) →
      ArenasExtend s out.2 ∧ RepPhysFailed out.2 rows ∧
      ∀ names' map', out.1 = .Ok (names', map') →
        (∀ n ∈ names'.val, n.val < arenaLen out.2.env.names) ∧
        (∀ p ∈ map'.val, p.1.val < arenaLen out.2.env.names ∧ p.2.val < arenaLen out.2.env.names) := by
  partial_induct inductive.Nested.recursor_names_loop
  intro loop ih it s names map out call phys base entries known mapped
  obtain ⟨⟨next, nextIt⟩, step, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases enumerate_next_cases' step with ⟨_, rfl⟩ | ⟨fit, rfl, sliceEq, _, _⟩
  · cases Result.ok_injective call
    refine ⟨ArenasExtend.refl _, phys, ?_⟩
    intro names' map' accepted
    cases core.result.Result.Ok.inj accepted
    exact ⟨known, mapped⟩
  · obtain ⟨⟨old, firstEnv⟩, oldCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    iterate 3 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨first, firstCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨part, render, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨⟨new, nextEnv⟩, newCall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨firstGrow, firstPhys, firstLe, oldBound⟩ :=
      recursorNameStep phys (entries _ (List.getElem_mem fit)) ⟨"rec", strToUTF8_of_bytes (bv_strOfString (strOfString_toStr (lit_fits "rec" (by decide))))⟩ oldCall
    have firstMem : first ∈ inds.val :=
      List.mem_of_getElem? (Layered.Terms.slice_index_usize_val firstCall)
    have utf8 : ∃ str, strToUTF8? part = some str :=
      ⟨_, strToUTF8_of_bytes (bv_strOfString render)⟩
    obtain ⟨secondGrow, secondPhys, secondLe, newBound⟩ :=
      recursorNameStep firstPhys (Nat.lt_of_lt_of_le (base _ firstMem) firstLe) utf8 newCall
    have le := firstLe.trans secondLe
    have grow := firstGrow.trans secondGrow
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    split at call
    · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨grow, secondPhys, fun _ _ accepted => by cases accepted⟩
    · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      split at call
      · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨grow, secondPhys, fun _ _ accepted => by cases accepted⟩
      · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        obtain ⟨⟨_, _⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
        simp only [Aeneas.Std.uncurry_apply_pair] at call
        split at call
        · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          cases Result.ok_injective call
          exact ⟨grow, secondPhys, fun _ _ accepted => by cases accepted⟩
        · obtain ⟨names', pushNames, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          obtain ⟨map', pushMap, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
          have namesBound : ∀ n ∈ names'.val, n.val < arenaLen nextEnv.names := by
            intro n mem
            rw [Layered.Check.vec_push_val pushNames, List.mem_append, List.mem_singleton] at mem
            rcases mem with mem | rfl
            · exact Nat.lt_of_lt_of_le (known _ mem) le
            · exact Nat.lt_of_lt_of_le oldBound secondLe
          have mapBound : ∀ p ∈ map'.val, p.1.val < arenaLen nextEnv.names ∧ p.2.val < arenaLen nextEnv.names := by
            intro p mem
            rw [Layered.Check.vec_push_val pushMap, List.mem_append, List.mem_singleton] at mem
            rcases mem with mem | rfl
            · exact ⟨Nat.lt_of_lt_of_le (mapped _ mem).1 le, Nat.lt_of_lt_of_le (mapped _ mem).2 le⟩
            · exact ⟨Nat.lt_of_lt_of_le oldBound secondLe, newBound⟩
          obtain ⟨remaining, finalPhys, bounds⟩ := ih _ _ _ _ _ call secondPhys
            (fun i mem => Nat.lt_of_lt_of_le (base i mem) le)
            (fun i mem => Nat.lt_of_lt_of_le (entries i (sliceEq ▸ mem)) le) namesBound mapBound
          exact ⟨grow.trans remaining, finalPhys, bounds⟩

/-- N2.2 `Nested.recursor_names`: allocates fresh auxiliary recursor names (`T₀.rec_k`) and builds
`recmap`, preserving `RepPhysFailed` and `ArenasExtend` with in-range output names. -/
theorem nested_recursor_names_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {inds : Slice inductive.Ind} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hinds : ∀ ind ∈ inds.val, IndNamesIn (arenaLen s.env.names) ind)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hcall : inductive.Nested.recursor_names nst s inds recnames = .ok (r, s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧
    ∀ auxrec recmap, r = .Ok (auxrec, recmap) →
      (∀ n ∈ auxrec.val, n.val < arenaLen s'.env.names) ∧
      (∀ p ∈ recmap.val, p.1.val < arenaLen s'.env.names ∧ p.2.val < arenaLen s'.env.names) := by
  unfold inductive.Nested.recursor_names at hcall
  obtain ⟨prior, priorCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨tail, tailCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨it, iterCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨enumerated, enumerateCall, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  have priorEq : prior.val = recnames.val := by
    unfold alloc.slice.Slice.to_vec at priorCall
    obtain ⟨copy, step, priorCall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok priorCall
    cases Result.ok_injective priorCall
    have spec := Slice.clone_spec (s := recnames) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
    rw [step, WP.spec_ok] at spec
    exact (congrArg Slice.val spec).symm
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at enumerateCall
  cases Result.ok_injective enumerateCall
  unfold core.slice.Slice.iter at iterCall
  cases Result.ok_injective iterCall
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeFromUsizeSlice at tailCall
  dsimp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index] at tailCall
  split at tailCall
  · cases Result.ok_injective tailCall
    exact nestedRecNamesPhysLoop inds nst rows _ _ _ _ _ hcall hp (fun i mem => (hinds i mem).1.1)
      (fun i mem => (hnst.inds i (List.mem_of_mem_drop (by simpa [Slice.drop, Slice.from_val, alloc.vec.Vec.val] using mem))).1.1)
      (priorEq.symm ▸ hrecn) (by simp [alloc.vec.Vec.new])
  · simp at tailCall


/-- N3.1 `Nested.check_container_levels`: checks container universe-level constraints (allocating
substituted level terms in `s.t`), leaving all non-`t` fields unchanged and preserving
`TermsOnlyPhys` and `ArenasExtend` (works identically inside and outside `with_saved_decls`). -/
theorem nested_check_container_levels_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hrows : EnvRows s.env rows)
    (henvH : EnvHandlesIn s.t rows) (henvN : EnvNamesIn rows (arenaLen s.env.names))
    (hnst : NestedWF nst s)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.Nested.check_container_levels nst s result indexLevels = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' := by
  sorry

/-- N3.2 `Nested.restore`: replaces auxiliary type, constructor, and recursor heads by their
nested occurrences via `Nested.bind` + `Terms::subst`, leaving all non-`t` fields unchanged and
preserving `TermsOnlyPhys` and `ArenasExtend` (usable both inside and outside `with_saved_decls`). -/
theorem nested_restore_term_sim {nst : inductive.Nested} {s s' : parse.Input}
    {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore nst s e recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

private theorem DeclHandlesIn.grow_bounds {s t : term.Terms} {d : env.Decl}
    (terms : termLen s.scope ≤ termLen t.scope) (levels : arenaLen s.u.levels ≤ arenaLen t.u.levels)
    (h : DeclHandlesIn s d) : DeclHandlesIn t d := by
  refine ⟨h.1.trans_le terms, ?_⟩
  have rest := h.2
  cases kind : d.kind <;> simp only [kind] at rest ⊢
  all_goals first
    | exact rest.trans_le terms
    | exact ⟨rest.1.trans_le levels, rest.2.trans_le levels⟩
    | exact fun r hr => (rest r hr).trans_le terms

private theorem DeclNamesIn.grow_bound {a b : Nat} {d : env.Decl}
    (len : a ≤ b) (h : DeclNamesIn a d) : DeclNamesIn b d := by
  refine ⟨h.1.trans_le len, fun p hp => (h.2.1 p hp).trans_le len, ?_⟩
  have rest := h.2.2
  cases kind : d.kind <;> simp only [kind] at rest ⊢
  all_goals first
    | exact rest.trans_le len
    | exact ⟨fun n hn => (rest.1 n hn).trans_le len, fun n hn => (rest.2 n hn).trans_le len⟩
    | exact ⟨rest.1.trans_le len, fun r hr => (rest.2 r hr).trans_le len⟩

private theorem NestedWF.grow_bounds {a b : parse.Input} {nst : inductive.Nested}
    (h : NestedWF nst a) (terms : termLen a.t.scope ≤ termLen b.t.scope)
    (levels : arenaLen a.t.u.levels ≤ arenaLen b.t.u.levels)
    (names : arenaLen a.env.names ≤ arenaLen b.env.names) : NestedWF nst b := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, h.terms.groups, ?_⟩, h.noLocalNames, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨ty, val⟩ := h.terms.locals l hl
    exact ⟨ty.trans_le terms, fun v hv => (val v hv).trans_le terms⟩
  · exact fun p hp => (h.terms.params p hp).trans_le terms
  · exact fun l hl => (h.terms.levels l hl).trans_le levels
  · exact fun i hi => DeclHandlesIn.grow_bounds terms levels (h.terms.inds i hi)
  · exact fun c hc => DeclHandlesIn.grow_bounds terms levels (h.terms.ctors c hc)
  · exact fun p hp => (h.terms.mapping p hp).trans_le terms
  · intro p hp
    obtain ⟨first, second⟩ := h.terms.replaced p hp
    exact ⟨first.trans_le terms, second.trans_le terms⟩
  · exact fun p hp => (h.ps p hp).trans_le names
  · intro i hi
    obtain ⟨base, ctorNames, allNames⟩ := h.inds i hi
    exact ⟨DeclNamesIn.grow_bound names base, fun c hc => (ctorNames c hc).trans_le names,
      fun n hn => (allNames n hn).trans_le names⟩
  · exact fun n hn => (h.indNames n hn).trans_le names
  · intro c hc
    obtain ⟨row, parent⟩ := h.ctors c hc
    exact ⟨DeclNamesIn.grow_bound names row, parent.trans_le names⟩
  · exact fun p hp => (h.mappingNames p hp).trans_le names
  · intro p hp
    obtain ⟨x, y, z⟩ := h.ctorMapping p hp
    exact ⟨x.trans_le names, y.trans_le names, z.trans_le names⟩
  · exact fun n hn => (h.skipNames n hn).trans_le names

private theorem nestedRestoreAllLoopFrame (recmap : Slice (U32 × U32)) (nst : inductive.Nested) :
    ∀ (it : core.slice.iter.Iter U32) (s : parse.Input) (acc : alloc.vec.Vec U32) out,
      inductive.Nested.restore_all_loop recmap it nst s acc = .ok out →
      TermsOnlyPhys s → NestedWF nst s →
      (∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names) →
      (∀ e ∈ sliceRest it, e.val < termLen s.t.scope) →
      (∀ e ∈ acc.val, e.val < termLen s.t.scope) →
      out.2 = { s with t := out.2.t } ∧ ArenasExtend s out.2 ∧ TermsOnlyPhys out.2 ∧
        ∀ out' : alloc.vec.Vec U32, out.1 = .Ok out' →
          out'.val.length = acc.val.length + (sliceRest it).length ∧
          ∀ e ∈ out'.val, e.val < termLen out.2.t.scope := by
  intro it s acc out
  generalize measure : (sliceRest it).length = n
  induction n using Nat.strong_induction_on generalizing it s acc out
  rename_i n ih
  intro call ht hw hm hes hacc
  rw [inductive.Nested.restore_all_loop.eq_def] at call
  obtain ⟨⟨next, it'⟩, iter, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest iter
  cases next with
  | none =>
    have empty : sliceRest it = [] := by
      cases h : sliceRest it with
      | nil => rfl
      | cons x xs => rw [h] at head; cases head
    cases Result.ok_injective call
    refine ⟨rfl, ArenasExtend.refl _, ht, fun _ accepted => ?_⟩
    cases accepted
    rw [empty, List.length_nil] at measure
    simpa [← measure] using hacc
  | some e =>
    obtain ⟨⟨r, mid⟩, restore, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have mem : e ∈ sliceRest it := List.mem_of_mem_head? head.symm
    obtain ⟨same, grown, hmid, bounded⟩ := nested_restore_term_sim ht hw hm (hes e mem) restore
    have envEq := congrArg parse.Input.env same
    have lens := terms_prefix_lens ht.terms hmid.terms grown.1
    cases r with
    | Err error =>
      cases Result.ok_injective call
      exact ⟨same, grown, hmid, fun _ impossible => by cases impossible⟩
    | Ok value =>
      obtain ⟨acc', push, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      have accBound : ∀ x ∈ acc'.val, x.val < termLen mid.t.scope := by
        intro x mem
        rw [Layered.Check.vec_push_val push, List.mem_append, List.mem_singleton] at mem
        rcases mem with prev | rfl
        · exact Nat.lt_of_lt_of_le (hacc x prev) lens.1
        · exact bounded x rfl
      have order : sliceRest it = e :: sliceRest it' := by
        cases h : sliceRest it with
        | nil => rw [h] at head; cases head
        | cons e' es =>
          rw [h] at head tail
          cases head
          rw [tail]
          rfl
      have less : (sliceRest it').length < n := by
        rw [← measure, order, List.length_cons]
        omega
      obtain ⟨same', grown', final, shape⟩ := ih _ less it' mid acc' out rfl call hmid
        (hw.grow_bounds lens.1 lens.2 (by rw [envEq]))
        (by rwa [envEq])
        (fun x mem => Nat.lt_of_lt_of_le (hes x (sliceRest_tail_mem tail mem)) lens.1) accBound
      refine ⟨same'.trans (congrArg (fun s : parse.Input => {s with t := out.2.t}) same),
        Layered.Sim.ArenasExtend.trans grown grown', final, ?_⟩
      intro out' accepted
      obtain ⟨len, outBound⟩ := shape out' accepted
      rw [Layered.Check.vec_push_val push, List.length_append, List.length_singleton] at len
      rw [← measure, order, List.length_cons]
      exact ⟨by omega, outBound⟩

/-- N3.2a `Nested.restore_all`: maps `nested_restore_term_sim` across a slice of expressions,
leaving all non-`t` fields unchanged and preserving `ArenasExtend` and `TermsOnlyPhys` (usable
both inside and outside `with_saved_decls`). -/
theorem nested_restore_all_sim {nst : inductive.Nested} {s s' : parse.Input}
    {es : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hes : ∀ e ∈ es.val, e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_all nst s es recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ out, r = .Ok out → out.val.length = es.val.length ∧
      ∀ e ∈ out.val, e.val < termLen s'.t.scope := by
  unfold inductive.Nested.restore_all at hcall
  obtain ⟨it, start, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at start
  cases Result.ok_injective start
  obtain ⟨same, grow, phys, exit⟩ := nestedRestoreAllLoopFrame recmap nst _ s _ (r, s') hcall ht hnst hrm
    (by simpa [sliceRest] using hes) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  refine ⟨same, grow, phys, ?_⟩
  intro out accepted
  simpa [sliceRest, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val] using exit out accepted

/-- N3.3 `Nested.restore_binders`: restores binder domains and body of a recursor type or rule RHS,
leaving all non-`t` fields unchanged and preserving `TermsOnlyPhys` and `ArenasExtend`. -/
theorem nested_restore_binders_sim {nst : inductive.Nested} {s s' : parse.Input}
    {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_binders nst s e recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N3.4 `Nested.restore_recursor`: restores one generated recursor (`name`, `ty`, each `Rule.ctor`
via `ctor_mapping`, each `Rule.rhs` via `restore_binders`, and `induct` head), leaving all non-`t`
fields unchanged and preserving `TermsOnlyPhys` and `ArenasExtend`. -/
theorem nested_restore_recursor_sim {nst : inductive.Nested} {s s' : parse.Input}
    {d : env.Decl} {recmap : Slice (U32 × U32)}
    {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hd : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hcall : inductive.Nested.restore_recursor nst s d recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ d', r = .Ok d' → DeclHandlesIn s'.t d' ∧ DeclNamesIn (arenaLen s'.env.names) d' := by
  sorry

/-- N3.5 `Nested.restore_recursors`: restores the full generated recursor package (`RestoreViewsT`),
leaving all non-`t` fields unchanged and preserving `TermsOnlyPhys` and `ArenasExtend`. -/
theorem nested_restore_recursors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {generated : alloc.vec.Vec env.Decl}
    {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hgen : ∀ d ∈ generated.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hcall : inductive.Nested.restore_recursors nst s generated recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ rest, r = .Ok rest → rest.val.length = generated.val.length ∧
      ∀ d ∈ rest.val, DeclHandlesIn s'.t d ∧ DeclNamesIn (arenaLen s'.env.names) d := by
  sorry

/-- N3.6 `generate_auxiliary` (run inside `with_saved_decls` under `SavedDeclsActive`, pure source
via `HasTransfer`): executes S2–S6 on the expanded block, checks container levels, and restores all
recursors while preserving `IndFailCoreDuringSave`, `ContextWellFormed`, and `StorePhysOK` on both
`save_decls` paths. -/
theorem generate_auxiliary_sim {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₁)
    (hctx : ContextWellFormed s₁)
    (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (hnst : NestedWF nst s₁) (hwf : BlockInputsWF s₁ inds.val ctors.val)
    (haux : ∀ n ∈ auxrecnames.val, n.val < arenaLen s₁.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s₁.env.names ∧ p.2.val < arenaLen s₁.env.names)
    (hfresh : (∀ ind ∈ nst.inds.val, FreshOfAccepted k s₁ ind.d.«name») ∧
      (∀ c ∈ nst.ctors.val, FreshOfAccepted k s₁ c.d.«name») ∧
      (∀ n ∈ auxrecnames.val, FreshOfAccepted k s₁ n))
    (hcall : inductive.generate_auxiliary s₁ checks nst inds ctors auxrecnames recmap =
      .ok (r, s₂, checks')) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂ ∧
    ContextWellFormed s₂ ∧
    StorePhysOK checks' s₂.t.scope s₂.env.names ∧
    ∀ rec refl res idx rest, r = .Ok (rec, refl, res, idx, rest) →
      res.val < arenaLen s₂.t.u.levels ∧
      (∀ lv ∈ idx.val, lv.val < arenaLen s₂.t.u.levels) ∧
      (∀ d ∈ rest.val, DeclHandlesIn s₂.t d ∧ DeclNamesIn (arenaLen s₂.env.names) d) := by
  sorry

/-! ### §2.2 N5–N6 & S7: Public constructors, occurrences, restored checks, metadata, validation -/

/-- N5.1 `Nested.check_original_ctors`: checks the original submitted constructors under
`Fields.Restored` (`PubCtorEv`), preserving `RepPhysFailed`, `ArenasExtend`, and `StorePhysOK`. -/
theorem check_original_ctors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {result : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hwf : BlockInputsWF s inds.val ctors.val) (hres : result.val < arenaLen s.t.u.levels)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_original_ctors nst s checks inds ctors result =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

/-- N5.2 `Nested.check_occurrences`: infers every nested occurrence in `mapping` at the block's
parameters (`EntryEv`), preserving `RepPhysFailed`, `ArenasExtend`, and `StorePhysOK`. -/
theorem check_occurrences_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_occurrences nst s checks = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

/-- N6 `check_all_restored`: stages `checks` via `stage_store` (`inductive.rs:3572`) and checks
restored recursor types/rules, preserving `RepPhysFailed`, `ArenasExtend`, `StorePhysOK`, and
(when `HolderOK` holds on `checks` and `s.base_verdicts`) `HolderOK` on `checks'`. -/
theorem check_all_restored_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_all_restored s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

private theorem replace_phys {s s' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (phys : RepPhysFailed s rows) (names : DeclNamesIn (arenaLen s.env.names) d)
    (handles : DeclHandlesIn s.t d)
    (quot : ∀ str, d.kind = .Quot str → (quotKindOfStr? str).isSome)
    (call : inductive.replace s d = .ok s') :
    ArenasExtend s s' ∧ s'.t = s.t ∧ s'.env.names = s.env.names ∧
      RepPhysFailed s' (Function.update rows d.name (some d)) := by
  obtain ⟨envRows, hn, hm, hk, hi, ht⟩ := replace_rows phys.envRows call
  obtain ⟨holders, ledger, undo, compact⟩ := replace_env_fields call
  have ⟨declsFlat, deps⟩ :
      s'.env.decls.flat = s.env.decls.flat ∧ s'.dependencies = s.dependencies := by
    unfold inductive.replace at call
    simp only [lift, alloc.sync.Arc.new, bind_ok] at call
    obtain ⟨ev, put, done⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases Result.ok_injective done
    exact ⟨env_put_decls_flat put, rfl⟩
  have update (P : env.Decl → Prop) (hd : P d)
      (hp : ∀ n old, rows n = some old → P old) :
      ∀ n old, Function.update rows d.name (some d) n = some old → P old := by
    intro n old present
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at present
      exact present ▸ hd
    · rw [Function.update_of_ne same] at present
      exact hp n old present
  have phys' : RepPhysFailed s' (Function.update rows d.name (some d)) := by
    refine ⟨envRows, Layered.Session.NameKeysOK.congr_names phys.keys hn hm hk hi, ht ▸ phys.terms, ?_, ?_, ?_,
      ?_, ?_, ht ▸ phys.freshBase, compact ▸ phys.compactNone, ?_,
      deps ▸ phys.depsTail, ht ▸ phys.hintBasesUnpacked⟩
    · rw [ht, hn]; exact phys.termNames
    · rw [hn]; exact update _ names phys.envNames
    · rw [ht]; exact update _ handles phys.envHandles
    · intro n row str present
      exact update (fun r => ∀ tag, r.kind = .Quot tag → (quotKindOfStr? tag).isSome)
        quot (fun key old known tag => phys.quotValid key old tag known) n row present str
    · unfold InputUnpacked at *
      rw [ht, hn, hk, hm, hi, declsFlat]
      exact phys.unpacked
    · unfold Unleased at *
      rw [ht, holders, ledger, hn, hk, undo]
      exact phys.unleased
  have termsPrefix : TermsPrefix s.t s'.t := ht.symm ▸ Layered.Check.TermsPrefix.refl _
  have namesPrefix : NamesPrefix s.env s'.env := by
    unfold NamesPrefix
    rw [hn, hk]
    exact NamesPrefix.refl _
  exact ⟨arenasExtend_of_prefix_wf phys phys' termsPrefix namesPrefix, ht, hn, phys'⟩

private theorem install_metadata_loop_phys (recursive reflexive : Bool) (nested : Usize)
    (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s s' : parse.Input),
      inductive.install_inductive_metadata_loop iter s recursive reflexive nested result = .ok s' →
      ∀ rows, RepPhysFailed s rows →
      (∀ i ∈ sliceRest iter.fst, IndHandlesIn s.t i ∧ IndNamesIn (arenaLen s.env.names) i) →
      result.val < arenaLen s.t.u.levels →
      (∀ l ∈ sliceRest iter.snd, l.val < arenaLen s.t.u.levels) →
      ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
        (∀ n d, rows n = some d → n ∉ (sliceRest iter.fst).map (·.d.name) → rows' n = some d) := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter s s' call rows phys hinds hresult hidx
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases zip_slice_next next with ⟨rfl, _⟩ | ⟨ind, idx, rfl, hfst, hsnd⟩
  · cases Result.ok_injective call
    exact ⟨rows, ArenasExtend.refl _, rfl, phys, fun _ _ h _ => h⟩
  · obtain ⟨d, clone, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨ctors, hctors, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨allNames, hall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨ident, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨s₁, replace, rest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have same := decl_clone_eq clone
    subst d
    rw [vec_clone_ok (fun _ => rfl)] at hctors hall
    cases Result.ok_injective hctors
    cases Result.ok_injective hall
    rw [hfst] at hinds
    rw [hsnd] at hidx
    obtain ⟨handles, names⟩ := hinds ind List.mem_cons_self
    have idxBound := hidx idx List.mem_cons_self
    let row : env.Decl := { ind.d with
      kind := .Inductive ind.params ind.indices ind.ctors recursive reflexive nested ind.all result idx,
      identity := some ident }
    have hreplace : inductive.replace s row = .ok s₁ := replace
    have hnames : DeclNamesIn (arenaLen s.env.names) row :=
      ⟨names.1.1, names.1.2.1, names.2⟩
    have hhandles : DeclHandlesIn s.t row := ⟨handles.1, hresult, idxBound⟩
    obtain ⟨extend, ht, hn, phys₁⟩ := replace_phys phys hnames hhandles
      (by intro tag h; cases h) hreplace
    obtain ⟨rows', tail, ht', phys', keep⟩ := ih iter' s₁ s' rest _ phys₁
      (fun i hi => by rw [ht, hn]; exact hinds i (List.mem_cons_of_mem _ hi))
      (ht.symm ▸ hresult)
      (fun l hl => ht.symm ▸ hidx l (List.mem_cons_of_mem _ hl))
    refine ⟨rows', Layered.Sim.ArenasExtend.trans extend tail, ht'.trans ht, phys', ?_⟩
    intro n raw present fresh
    rw [hfst, List.map_cons, List.mem_cons, not_or] at fresh
    exact keep n raw (by rw [Function.update_of_ne fresh.1]; exact present) fresh.2

/-- S7.1 `install_inductive_metadata`: writes final `recursive`, `reflexive`, `nested`, `result`,
and `index_levels` onto every primary former row, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem install_inductive_metadata_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {indexLevels : Slice U32}
    (hp : RepPhysFailed s rows)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.install_inductive_metadata s inds recursive reflexive nested result
      indexLevels = .ok s') :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ inds.val.map (·.d.«name») → rows' n = some d) := by
  unfold inductive.install_inductive_metadata at hcall
  obtain ⟨i, hi, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  simpa only [sliceRest, Nat.zero_eq, List.drop_zero] using
    install_metadata_loop_phys recursive reflexive nested result _ s s' hcall rows hp
      (by simpa [sliceRest] using hinds) hres (by simpa [sliceRest] using hidx)

/-- S7.2 `validate_all`: runs dependency marking (`DepUndoOK`) and `builtins::validate`
(`ReservedOK`), preserving `RepPhysFailed`, `ArenasExtend`, and `s'.env = s.env`. -/
theorem validate_all_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hused : ∀ n, (used.map.contents.lookup n).isSome → n.val < arenaLen s.env.names)
    (hcall : inductive.validate_all s used = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows := by
  sorry

/-! ### §2.3 Fast-path routing (`may_have_nested`) -/

/-- Block-head occurrence predicate matching `may_have_nested` (`inductive.rs:3675-3744`):
a subterm reachable from `roots` mentions a name in `blockNames` as a `Const` head, a `Proj`
owner, or (when `natLit`/`strLit` holds) a `Nat`/`Str` literal. -/
def HasBlockOcc (sc : scope_backend.Storage) (blockNames : List U32) (natLit strLit : Bool)
    (roots : List U32) : Prop :=
  ∃ r ∈ roots, ∃ e, ZeroRankNodeReaches sc r e ∧ match termCell sc e.val with
    | some (.Const n _) => n ∈ blockNames
    | some (.Proj n _ _) => n ∈ blockNames
    | some (.Nat _) => natLit = true
    | some (.Str _) => strLit = true
    | _ => False

/-- No subterm reachable from `root` in `s.t.scope` is a `nested_container_hit` (`inductive.rs:3617`,
`np > 0`, `args.length ≥ np`) whose container parameter prefix has a block occurrence. -/
def NoNestedContainerHit (s : parse.Input) (rows : U32 → Option env.Decl)
    (blockNames : List U32) (natLit strLit : Bool) (root : U32) : Prop :=
  ∀ e hd args container ls cd np ix cs rec refl nst all res lv,
    ZeroRankNodeReaches s.t.scope root e →
    SpineOf s.t.scope e hd args →
    termCell s.t.scope hd.val = some (.Const container ls) →
    rows container = some cd →
    cd.kind = .Inductive np ix cs rec refl nst all res lv →
    0 < np.val → np.val ≤ args.length →
    ¬ HasBlockOcc s.t.scope blockNames natLit strLit (args.take np.val)

/-- §2.3 `inductive.may_have_nested` (`.Generated` route): pure read-only check. Returning `false`
guarantees that the first former and every constructor peel `np` leading `Pi`s and that no
constructor body below those `np` binders contains a nested container hit mentioning the block
(the exact premise needed for `ReplaceQueueAt ... [] syn.seeds syn.seeds []`). -/
theorem may_have_nested_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hne : 0 < inds.val.length)
    (hcall : inductive.may_have_nested s inds ctors .Generated = .ok false) :
    let np := (inds.val[0]'hne).params.val
    let blockNames := inds.val.map (·.d.«name»)
    ∃ (natLit strLit : Bool) (namesS : Slice U32),
      namesS.val = blockNames ∧
      inductive.literal_has_occ s.env (Array.to_slice term.NAT_LITERAL_NAMES) namesS = .ok natLit ∧
      inductive.literal_has_occ s.env (Array.to_slice term.STRING_LITERAL_NAMES) namesS = .ok strLit ∧
      (∃ fBody, PeelsPis s.t.scope np (inds.val[0]'hne).d.ty fBody) ∧
      (∀ c ∈ ctors.val, ∃ body,
        PeelsPis s.t.scope np c.d.ty body ∧
        NoNestedContainerHit s rows blockNames natLit strLit body) := by
  sorry

/-! ### The invariant between the stages of an accepted safe block check (`stateful-layer-m3-inductive.md` §2.4)

Stated on the accepted path only: refusals go through the frames and `IndFailCore`. The witness of §2.1 stays
outside the invariant; each stage lemma concludes its own clauses about the values it produces. -/

/-- The former row `declare_checked_inductives` inserts for `i` (`inductive.rs:1436-1471`): `i.d` with the inductive
kind (the block's parameter count from the first former `i₀`, the block's names, its recursion flag, result level and
`i`'s index level) and the inductive identity. -/
def blockFormerRow (i₀ i : inductive.Ind) (names : alloc.vec.Vec U32) (recursive : Bool) (result index : U32) :
    env.Decl :=
  { i.d with
    kind := .Inductive i₀.params i.indices i.ctors recursive i.reflexive i.nested names result index
    identity := some (alloc.sync.Arc.new
      (.Inductive i.params i.indices i.ctors i.all i.nested i.recursive i.reflexive i.d.unsafe_)) }

/-- The constructor row `declare_constructors` inserts for `c` (`inductive.rs:3875`): `c.d` with the constructor
kind; its identity stays as lowered (`none`). -/
def blockCtorRow (np : Usize) (c : inductive.Ctor) : env.Decl :=
  { c.d with kind := .Constructor c.induct np c.fields }

/-- The rows after inserting `ds` in order into `rows` (`insert_decl` writes each row at its name). -/
def rowsAfter (rows : U32 → Option env.Decl) (ds : List env.Decl) : U32 → Option env.Decl :=
  ds.foldl (fun r d => Function.update r d.name (some d)) rows

/-- m3-inductive §2.4: the fields of the input a block check may change between its entry `s` and a stage `cur`: the
terms, the environment, the cached context and its generation counter, the package verdicts, the string-package flag,
the dependency, level-parameter and parameter-mask memos with their work lists and undo log, and the transaction flag.
Every other field (the jobs, the store pool, the fingerprints, the views, the parser maps, the base verdicts, the
transaction, …) is `s`'s, so the positive clauses of `Rep` that read only those transport from the entry `Rep`. S0 and the routes carry it
beside the stage invariant (`BlockFrontOut.frame`, `BlockRouteOk`). -/
def BlockInputFrame (s cur : parse.Input) : Prop :=
  cur = { s with
    t := cur.t, env := cur.env, context := cur.context, generations := cur.generations,
    package_verdicts := cur.package_verdicts, string_package := cur.string_package,
    dependencies := cur.dependencies, dep_todo := cur.dep_todo, level_param_ids := cur.level_param_ids,
    level_masks := cur.level_masks, param_mask_table := cur.param_mask_table, param_mask_ids := cur.param_mask_ids,
    expr_param_ok := cur.expr_param_ok, param_todo := cur.param_todo, dependency_undo := cur.dependency_undo,
    transaction_failed := cur.transaction_failed }

/-- m3-inductive §2.4: after a stage of an accepted run on a safe block from `s`, the input `cur` has grown from `s`,
its rows are the ghost's rows with the fresh stage rows `ds` inserted (S0 freshness), every stage row is in range and
closed (`DeclFacts`, the semantic handoff to the next stage), the failed-level core
(physical part, forward rows, marks, caches) holds at those rows so that a refusing stage hands `IndFailCore` to the
frames (`BlockStageInv.failCore`), the checker store `checks` is the `stage_store` one or one a checker left over the
same terms (physically, and as a `StoreInv` at the world and ghost of the checker that left it, a world the input's
static world extends while the store's generation is unset or is the context's, `nbe.Store.for_context`'s keep
condition;
`BlockStageInv.stage_store_inv` is the handoff: when a spelling insertion refreshed the context, the next
`stage_store` resets the store to `Ghost.init`; the base verdicts' holder is `caches.baseHolder`), the cached context is well formed and has progressed from `s`'s, and the
input is not poisoned. -/
structure BlockStageInv (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (ds : List env.Decl)
    (cur : parse.Input) (checks : nbe.Store) : Prop where
  arenas : ArenasExtend s cur
  phys : RepPhysFailed cur (rowsAfter g.rows ds)
  rowsForward : RepRowsForward cur k { g with rows := rowsAfter g.rows ds }
  marks : RepMarks cur k { g with rows := rowsAfter g.rows ds } ctr
  caches : RepCachesFailed cur
  fresh : ∀ d ∈ ds, g.rows d.name = none
  stageRows : ∀ d ∈ ds, DeclNamesIn (arenaLen cur.env.names) d ∧ DeclHandlesIn cur.t d
  stageFacts : ∀ d ∈ ds, Check.DeclFacts cur.t cur.env d
  stageLive : EnvOK cur.t cur.env synthetic.Context.LIVE (rowsAfter g.rows ds)
  store : StorePhysOK checks cur.t.scope cur.env.names
  holder : HolderOK cur.t cur.env checks.verdict_known checks.native
  storeInv : ∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
    Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
    ((checks.generation = none ∨ checks.generation = some cur.context.generation) →
      ∀ kn, nbe.Known.new cur.env cur.context = .ok kn →
        Layered.Nbe.WorldExtends W (staticWorld cur.t cur.env cur.context kn))
  context : CachedContextOK cur
  progress : ContextProgress cur s
  unpoisoned : cur.transaction_failed = false

/-- m3-inductive §1.5–§1.6 and §2.4: the physical facts retained at a block stage outside a declaration save. -/
structure BlockStagePhys (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (ds : List env.Decl) (cur : parse.Input) (checks : nbe.Store) : Prop where
  unpoisoned : cur.transaction_failed = false
  arenas : ArenasExtend s₀ cur
  phys : RepPhysFailed cur (rowsAfter g.rows ds)
  rowsForward : RepRowsForward cur k { g with rows := rowsAfter g.rows ds }
  marks : RepMarks cur k { g with rows := rowsAfter g.rows ds } ctr
  caches : RepCachesFailed cur
  context : CachedContextOK cur
  store : StorePhysOK checks cur.t.scope cur.env.names

theorem BlockStagePhys.failCore {s₀ cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks : nbe.Store} (h : BlockStagePhys s₀ k g ctr ds cur checks) :
    IndFailCore s₀ k g ctr cur :=
  ⟨h.unpoisoned, h.arenas, rowsAfter g.rows ds, h.phys, h.rowsForward, h.marks, h.caches⟩

theorem BlockStageInv.toPhys {s₀ cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks : nbe.Store} (h : BlockStageInv s₀ k g ctr ds cur checks) :
    BlockStagePhys s₀ k g ctr ds cur checks :=
  ⟨h.unpoisoned, h.arenas, h.phys, h.rowsForward, h.marks, h.caches, h.context, h.store⟩

private theorem store_names_grow_bound {st : nbe.Store} {a b : verified_arena.Arena (alloc.sync.Arc Str)}
    (bounded : StoreNamesOK st a) (len : arenaLen a ≤ arenaLen b) : StoreNamesOK st b := by
  refine ⟨?_, ?_⟩
  · intro i u read
    have old := bounded.lvlNames i u read
    cases u <;> simp only [UnivNamesIn] at old ⊢
    all_goals first | exact old | exact old.trans_le len
  · intro i slot read
    have old := bounded.valNames i slot read
    cases value : slot.val with
    | Neutral head args =>
      cases head <;> simp only [value] at old ⊢ <;> first | exact old | exact old.trans_le len
    | _ => all_goals simp only [value]

/-- A discovery step grows terms and names while preserving the original row map. -/
private theorem BlockStagePhys.of_input_names {s₀ s s' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store}
    (h : BlockStagePhys s₀ k g ctr ds s checks)
    (phys : RepPhysFailed s' (rowsAfter g.rows ds))
    (pass : NestedInputNames s s') (grow : ArenasExtend s s') :
    BlockStagePhys s₀ k g ctr ds s' checks := by
  have shape := pass.fields
  have env := pass.env
  have termsLe := arenaLen_le_of_extends h.phys.terms.store.terms.store.packed
    phys.terms.store.terms.store.packed grow.2.2.1.packed
  have namesLe := env.growth.1
  have storeNames := store_names_grow_bound h.store.names namesLe
  refine ⟨by rw [shape]; exact h.unpoisoned, h.arenas.trans grow, phys, ?_, ?_, ?_,
    pass.cached h.context, ⟨h.store.termsIn.mono termsLe, storeNames⟩⟩
  · intro r hr
    obtain ⟨n, raw, present, den⟩ := h.rowsForward r hr
    exact ⟨n, raw, present, den.mono grow⟩
  · have journal := env.journaled _ h.marks.journaled
    have nameChain := pairwise_snoc_extend h.marks.nameChain grow.2.1
    have old := h.marks.chain
    rw [List.pairwise_append] at old
    have chain : (g.marks.reverse.map (·.inpC.t) ++ [s'.t]).Pairwise TermsPrefix := by
      rw [List.pairwise_append]
      refine ⟨old.1, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst y
      exact (old.2.2 x hx s.t (List.mem_singleton_self _)).trans grow.1
    rw [shape]
    exact ⟨h.marks.mark, h.marks.views.congr rfl rfl, h.marks.readers, h.marks.transaction,
      h.marks.parents, h.marks.owners, journal, chain, nameChain, h.marks.depUndo, h.marks.outermost,
      h.marks.depUndoDesc, h.marks.outermostUndo, h.marks.constant, h.marks.model⟩
  · refine ⟨?_, ⟨by rw [shape]; exact h.caches.constant.1, env.written.trans h.caches.constant.2⟩⟩
    have base : s'.base_verdicts = s.base_verdicts := by rw [shape]
    rw [base]
    exact h.caches.baseHolder.grow grow.2.2.1 grow.2.2.2.1
      (IndexExtends.of_extends env.keys) (IndexExtends.of_extends env.names) pass.rowsKept

/-- Term-only updates preserve the physical stage at its fixed row map. -/
private theorem BlockStagePhys.of_terms_growth {s₀ s s' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks checks' : nbe.Store}
    (h : BlockStagePhys s₀ k g ctr ds s checks)
    (phys : RepPhysFailed s' (rowsAfter g.rows ds))
    (shape : s' = { s with t := s'.t }) (grow : ArenasExtend s s')
    (store : StorePhysOK checks' s'.t.scope s'.env.names) :
    BlockStagePhys s₀ k g ctr ds s' checks' := by
  let next := s'.t
  have eq : s' = { s with t := next } := shape
  rw [eq] at phys grow store ⊢
  refine ⟨h.unpoisoned, h.arenas.trans grow, phys, ?_, ?_, ?_, ?_, store⟩
  · intro r hr
    obtain ⟨n, raw, present, den⟩ := h.rowsForward r hr
    exact ⟨n, raw, present, den.mono grow⟩
  · have old := h.marks.chain
    rw [List.pairwise_append] at old
    refine { h.marks with views := h.marks.views.congr rfl rfl, chain := ?_ }
    rw [List.pairwise_append]
    refine ⟨old.1, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    exact (old.2.2 x hx s.t (List.mem_singleton_self _)).trans grow.1
  · exact ⟨h.caches.baseHolder.grow grow.2.2.1 grow.2.2.2.1
      (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _), h.caches.constant⟩
  · exact h.context

section

open Leap.Refinement.Fixpoint

private theorem nested_new_terms_only {s out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    (h : inductive.Nested.new s checks inds ctors = .ok (r, out, checks')) :
    out = { s with t := out.t } := by
  unfold inductive.Nested.new inductive.Nested.new_inner at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨params, _⟩, _, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases params with
  | Err err =>
    cases Result.ok_injective h
    rfl
  | Ok params =>
    iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- m3-inductive §2.2 N1.1: opening the block parameters preserves the physical stage on either verdict. -/
theorem nested_new_stage_phys {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    (hstage : BlockStagePhys s₀ k g ctr ds s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hcall : inductive.Nested.new s checks inds ctors = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ BlockStagePhys s₀ k g ctr ds s' checks' ∧
    ∀ nst, r = .Ok nst → NestedWF nst s' := by
  obtain ⟨grow, _, phys, store, _, nested⟩ := nested_new_sim hstage.phys hwf hstage.store hcall
  exact ⟨grow, hstage.of_terms_growth phys (nested_new_terms_only hcall) grow store, nested⟩

end

/-- m3-inductive §2.2 N1.3: constructor discovery preserves the physical stage on either verdict. -/
theorem nested_replace_ctors_stage_phys {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store} {nst nst' : inductive.Nested}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hstage : BlockStagePhys s₀ k g ctr ds s checks) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.replace_ctors nst s = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ BlockStagePhys s₀ k g ctr ds s' checks ∧ NestedWF nst' s' := by
  obtain ⟨grow, phys, nested⟩ := nested_replace_ctors_sim hstage.phys hnst hcall
  obtain ⟨pass, _⟩ := replaceCtorsNames hcall hnst.noLocalNames hstage.phys.keys.tables hstage.phys.compactNone
  exact ⟨grow, hstage.of_input_names phys pass grow, nested⟩

/-- m3-inductive §1.6 at a stage: the stage invariant gives the failed core every refusing stage hands to the
frames. -/
theorem BlockStageInv.failCore {s cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks : nbe.Store} (h : BlockStageInv s k g ctr ds cur checks) :
    IndFailCore s k g ctr cur :=
  ⟨h.unpoisoned, h.arenas, rowsAfter g.rows ds, h.phys, h.rowsForward, h.marks, h.caches⟩

/-- m3-inductive §2.4 with §1.5: inside `with_saved_decls` (N3), entered at `s₁` from a stage of the block started at
`s₀`, the stage invariant of the expanded block's rows with the save held in the mode the declaration-map borrow chose
(the during-save physical core carries `SavedDeclsMode`; `EnvJournaledDuringSave`), with the same semantic handoff as
`BlockStageInv`; the physical core is the during-save one, since `Unleased` does not hold while the save is held. The
cached context stays well formed; its progress from the block's entry and `transaction_failed` are left out
deliberately: `guarded` sets the flag and a row inserted at a spelling may refresh the context inside the save (§1.5). -/
structure BlockStageInvDuringSave (s₀ s : parse.Input) (saved : env.SavedDecls) (k : Model.K) (g : RepGhost)
    (ctr : Nat) (s₁ : parse.Input) (ds : List env.Decl) (cur : parse.Input) (checks : nbe.Store) : Prop where
  arenas₀ : ArenasExtend s₀ cur
  arenas₁ : ArenasExtend s₁ cur
  outer : OuterMarksUntouched s₁ cur
  phys : RepPhysFailedDuringSave s saved cur (rowsAfter g.rows ds)
  rowsForward : RepRowsForward cur k { g with rows := rowsAfter g.rows ds }
  journal : EnvJournaledDuringSave s saved g cur.env
  caches : RepCachesFailed cur
  stageRows : ∀ d ∈ ds, DeclNamesIn (arenaLen cur.env.names) d ∧ DeclHandlesIn cur.t d
  stageFacts : ∀ d ∈ ds, Check.DeclFacts cur.t cur.env d
  stageLive : EnvOK cur.t cur.env synthetic.Context.LIVE (rowsAfter g.rows ds)
  viewsIdle : cur.views.current = none
  localViewEmpty : mapLen cur.views.local = .ok 0#usize
  store : StorePhysOK checks cur.t.scope cur.env.names
  holder : HolderOK cur.t cur.env checks.verdict_known checks.native
  storeInv : ∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
    Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
    ((checks.generation = none ∨ checks.generation = some cur.context.generation) →
      ∀ kn, nbe.Known.new cur.env cur.context = .ok kn →
        Layered.Nbe.WorldExtends W (staticWorld cur.t cur.env cur.context kn))
  context : CachedContextOK cur

/-- m3-inductive §1.5 at an N3 stage: the during-save invariant gives the during-save failed core. -/
theorem BlockStageInvDuringSave.failCore {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store}
    (h : BlockStageInvDuringSave s₀ s saved k g ctr s₁ ds cur checks) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ cur :=
  ⟨h.arenas₀, h.arenas₁, h.outer, rowsAfter g.rows ds, h.phys, h.rowsForward, h.journal, h.caches⟩

/-- m3-inductive §1.5: the cached context used by a checker refers only to interned names. -/
private theorem cached_context_names_in {s : parse.Input} {rows : U32 → Option env.Decl}
    (hc : CachedContextOK s) (hrows : EnvRows s.env rows) (hnt : NameTablesOK s.env)
    (hmap : NameMapTotal s.env) (hroute : SpellingRouteTotal s) :
    ContextNamesIn s.context s.env.names := by
  have bounded : ∀ {text n}, SpellingText text →
      synthetic.resolve s.env s.context text = .ok (some n) →
      n.val < arenaLen s.env.names := by
    intro text n htext hresolve
    obtain ⟨o, ho⟩ := spelling_returns hrows hmap hroute htext
    cases Result.ok_injective ((hc.2.2.2 _ htext _ ho).symm.trans hresolve)
    exact hnt.1.some_lt (hnt.2.2.2.2.2.1 _ _ (spelling_positive hrows ho).1)
  have known : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text →
      (knownOptions s.context.known)[i]? = some o →
      ∀ (n : U32), o = some n → n.val < arenaLen s.env.names := by
    intro i text o ht ho n hn
    subst o
    exact bounded (known_spelling (List.mem_of_getElem? ht)) (hc.1 i text (some n) ht ho)
  refine ⟨?_, ?_⟩
  · intro o ho n hn
    subst o
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    have hlen : i < 25 := by
      simpa only [s.context.names.property, show (25#usize).val = 25 from rfl] using (List.getElem?_eq_some_iff.mp hi).1
    have htlen : i < synthetic.SPELLINGS.val.length := by simpa [synthetic.SPELLINGS.property] using hlen
    let text := synthetic.SPELLINGS.val[i]
    have ht : synthetic.SPELLINGS.val[i]? = some text := List.getElem?_eq_getElem htlen
    apply bounded (text := text) ⟨i, ht⟩
    have small : i < 2 ^ UScalarTy.Usize.numBits :=
      hlen.trans (25#usize).hBounds
    let j : Usize := UScalar.ofNatCore i small
    have hpos : synthetic.position text = .ok (some j) := by
      unfold synthetic.position core.slice.Slice.binary_search
      simp only [lift, bind_ok, Array.to_slice, Slice.from_val, synthetic.SPELLINGS.property]
      have hsearch := spelling_search_indexed ⟨i, hlen⟩
      dsimp only [Fin.val, Shared0A.Insts.CoreCmpOrd] at hsearch
      simp only [show (25#usize).val = 25 from rfl, text, hsearch, bind_ok]
      have fits : i < 2 ^ System.Platform.numBits := small
      simp [fits, core.result.Result.ok]
      exact UScalar.eq_of_val_eq rfl
    unfold synthetic.resolve
    rw [hpos, bind_ok, hc.2.1]
    simp [core.option.Option.and_then,
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
      Array.index_usize, j, hi]
  · unfold KnownNamesIn
    refine ⟨known 0 _ _ rfl rfl, known 1 _ _ rfl rfl, known 2 _ _ rfl rfl,
      known 3 _ _ rfl rfl, known 4 _ _ rfl rfl, known 5 _ _ rfl rfl, known 6 _ _ rfl rfl,
      known 7 _ _ rfl rfl, known 8 _ _ rfl rfl, known 9 _ _ rfl rfl, known 10 _ _ rfl rfl,
      known 11 _ _ rfl rfl, known 12 _ _ rfl rfl, known 13 _ _ rfl rfl⟩

/-- Saving only changes the declaration-map journal and its lease bookkeeping. -/
private theorem save_decls_reply_environment {ev ev' : env.Environment} {reply : DeclMapReply}
    {saved : env.SavedDecls} (hreply : ArcReplyOK ev.decls reply)
    (h : saveDeclsReply ev reply = .ok (saved, ev')) :
    ev' = { ev with
      decls := { (alloc.sync.Arc.deref ev.decls) with undo := ev'.decls.undo }
      decls_ledger := ev'.decls_ledger
      saved_decls_undo := ev'.saved_decls_undo } := by
  obtain ⟨o, back⟩ := reply
  cases o with
  | none =>
    have hb : back none = ev.decls := hreply.2 rfl
    unfold saveDeclsReply at h
    obtain ⟨⟨label, ledger⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    simp only [hb, lift, alloc.sync.Arc.clone, bind_ok] at h
    cases Result.ok_injective h
    rfl
  | some decls =>
    obtain ⟨heq, hb⟩ := hreply.1 decls rfl
    change ∀ y, back (some y) = y at hb
    subst decls
    unfold saveDeclsReply at h
    obtain ⟨begun, hbegin, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    simp only [hb, lift, bind_ok] at h
    cases Result.ok_injective h
    unfold storage.Map.begin at hbegin
    split at hbegin
    · cases Result.ok_injective hbegin
      rfl
    · obtain ⟨_, _, hbegin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hbegin
      cases Result.ok_injective hbegin
      rfl

/-- Opening the save preserves the declaration rows, cached context and checker store. -/
private theorem BlockStagePhys.open_save {s₀ s : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store}
    {reply : DeclMapReply} {saved : env.SavedDecls} {ev : env.Environment}
    (h : BlockStagePhys s₀ k g ctr ds s checks)
    (hreply : ArcReplyOK s.env.decls reply)
    (hsave : saveDeclsReply s.env reply = .ok (saved, ev)) :
    let entry := { s with env := ev, transaction_failed := true }
    SavedDeclsActive s saved entry ∧ RepPhysFailedDuringSave s saved entry (rowsAfter g.rows ds) ∧
      EnvJournaledDuringSave s saved g ev ∧ CachedContextOK entry ∧
      StorePhysOK checks entry.t.scope entry.env.names := by
  let entry := { s with env := ev, transaction_failed := true }
  change SavedDeclsActive s saved entry ∧ RepPhysFailedDuringSave s saved entry (rowsAfter g.rows ds) ∧
    EnvJournaledDuringSave s saved g ev ∧ CachedContextOK entry ∧
    StorePhysOK checks entry.t.scope entry.env.names
  have hp := h.phys
  have unleased := hp.unleased
  obtain ⟨mode, journal, rows, _, _, _, _, _⟩ :=
    save_decls_reply_spec
      (g := { g with rows := rowsAfter g.rows ds }) unleased.1
      unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hp.envRows h.marks.journaled hreply hsave
  have heq := save_decls_reply_environment hreply hsave
  have hn : ev.names = s.env.names := by rw [heq]
  have hk : ev.name_keys = s.env.name_keys := by rw [heq]
  have hm : ev.name_map = s.env.name_map := by rw [heq]
  have hi : ev.name_intern = s.env.name_intern := by rw [heq]
  have total := NameMapTotal.of_unpacked hp.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  have cache : CachedContextOK entry := by
    refine ⟨?_, h.context.2.1, h.context.2.2.1, ?_⟩
    · exact (ContextWellFormed.of_cached h.context).1 ev
    · intro text htext o ho
      obtain ⟨v, hv⟩ := total text
      have hv' : nameGet entry.env text = Result.ok v := by
        unfold nameGet at hv ⊢
        change storage.Map.get _ _ _ _ _ _ _ _ (alloc.sync.Arc.deref ev.name_map) text = .ok v
        rwa [hm]
      have hspell : parse.views.Input.spelling entry text = parse.views.Input.spelling s text := by
        rw [spelling_rows rows hv', spelling_rows hp.envRows hv]
        rfl
      have resolve : synthetic.resolve entry.env entry.context text =
          synthetic.resolve s.env s.context text := by
        unfold synthetic.resolve env.Environment.impl.name_map
        simp only [entry, hm]
      exact resolve.trans (h.context.2.2.2 text htext o (hspell.symm ▸ ho))
  have hphys : RepPhysFailedDuringSave s saved entry (rowsAfter g.rows ds) := by
    have hkeys : NameKeysOK ev := Layered.Session.NameKeysOK.congr_names hp.keys hn hm hk hi
    have hpacked : InputUnpacked entry := by dsimp only [entry]; rw [heq]; exact hp.unpacked
    refine ⟨rows, hkeys, hp.terms, ?_, ?_, hp.envHandles, hp.quotValid, hpacked, hp.freshBase,
      ?_, hp.depsTail, mode, ?_, hp.termsOnly.termsUnleased, hp.hintBasesUnpacked⟩
    · simpa only [entry, hn] using hp.termNames
    · simpa only [entry, hn] using hp.envNames
    · dsimp only [entry]
      rw [heq]
      exact hp.compactNone
    · dsimp only [entry]
      rw [heq]
      exact
        (show s.env.names_ledger.holders.val = [] ∧ s.env.names.leases = 0#usize ∧
          s.env.name_keys.leases = 0#usize from
          ⟨unleased.2.1, unleased.2.2.1, unleased.2.2.2.1⟩)
  refine ⟨⟨rfl, mode, rfl, hn, hk, ?_⟩, hphys, journal, cache, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simpa only [entry, hn] using h.store

/-- m3-inductive §1.5: opening the save preserves the current stage's rows, context and checker store. -/
private theorem BlockStageInv.open_save {s₀ s : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store}
    {reply : DeclMapReply} {saved : env.SavedDecls} {ev : env.Environment}
    (h : BlockStageInv s₀ k g ctr ds s checks)
    (hreply : ArcReplyOK s.env.decls reply)
    (hsave : saveDeclsReply s.env reply = .ok (saved, ev)) :
    let entry := { s with env := ev, transaction_failed := true }
    SavedDeclsActive s saved entry ∧
      BlockStageInvDuringSave s₀ s saved k g ctr entry ds entry checks ∧
      ContextNamesIn entry.context entry.env.names := by
  classical
  let entry := { s with env := ev, transaction_failed := true }
  change SavedDeclsActive s saved entry ∧
    BlockStageInvDuringSave s₀ s saved k g ctr entry ds entry checks ∧
    ContextNamesIn entry.context entry.env.names
  have hp := h.phys
  obtain ⟨active, phys, journal, cache, store⟩ := h.toPhys.open_save hreply hsave
  have rows := phys.envRows
  have heq := save_decls_reply_environment hreply hsave
  have hn : ev.names = s.env.names := by rw [heq]
  have hk : ev.name_keys = s.env.name_keys := by rw [heq]
  have hm : ev.name_map = s.env.name_map := by rw [heq]
  have reads (n : U32) : lookupDeclInMap ev.decls n = lookupDeclInMap s.env.decls n := by
    rw [rows.map, hp.envRows.map]
  have getOpt (n : U32) : ev.get_opt n = s.env.get_opt n := by
    rw [env_get_opt_rows rows, env_get_opt_rows hp.envRows]
  have extend : ArenasExtend s entry := by
    dsimp only [entry, ArenasExtend, NamesPrefix]
    rw [hn, hk]
    exact ArenasExtend.refl s
  have kept : RowsKept s.env ev :=
    fun m d found => ⟨d, (reads m).trans found, RowKept.refl d⟩
  have holder {key : nbe.Known} {native : NativeVerdicts} (old : HolderOK s.t s.env key native) :
      HolderOK entry.t entry.env key native :=
    old.grow extend.2.2.1 extend.2.2.2.1 (by rw [hk]; exact .refl _)
      (by rw [hn]; exact .refl _) kept
  have total := NameMapTotal.of_unpacked hp.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  have storeInvariant : ∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks ev ∧
      ((checks.generation = none ∨ checks.generation = some entry.context.generation) →
        ∀ kn, nbe.Known.new ev entry.context = .ok kn →
          Layered.Nbe.WorldExtends W (staticWorld entry.t ev entry.context kn)) := by
    obtain ⟨W, G, inv, reach⟩ := h.storeInv
    have stores := inv.transport (env' := ev) (s' := checks) (G' := G) inv.clearable
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid
      inv.scopesBound inv.lastScopeValid (hnat := inv.native) (hheadsEnv := fun hh k v n ls hpack hhas => by
        obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
        refine ⟨c, hslot, fun vw hvw hmeta => ?_, ?_⟩
        · have hv : nbe.View.class vw n = nbe.View.class { vw with env := s.env } n := by
            simp only [nbe.View.class, hvw, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
            have hn := reads n
            unfold lookupDeclInMap at hn
            rw [hn]
          rw [hv]
          exact hcls _ rfl hmeta
        · obtain ⟨b, hb⟩ := contains_decl_total rows n
          rw [hb]
          have same := (contains_decl_rows rows hb).trans (contains_decl_rows hp.envRows hcont).symm
          rw [Bool.eq_iff_iff.mpr same])
    refine ⟨W, G, stores, fun keep kn read => ?_⟩
    have oldKnown : nbe.Known.new s.env s.context = Result.ok kn :=
      (known_new_nonlive h.context.2.1).trans ((known_new_nonlive (ev := ev) cache.2.1).symm.trans read)
    refine (reach keep kn oldKnown).trans ⟨fun _ _ h => h, fun _ _ h => h,
      fun _ _ h => h, ?_, rfl, ?_, ?_⟩
    · intro n d hd
      have eq := congrArg
        (fun lookup : U32 → Result (Option env.Decl) =>
          if hl : ∃ row, lookup n = .ok (some row) then some (declInfo hl.choose) else none)
        (funext getOpt)
      exact eq.trans hd
    · intro n op hop
      have eq := congrArg
        (fun names => (staticWorld s.t { ev with names } s.context kn).natOp n) hn
      exact eq.trans hop
    · intro n ha
      refine ⟨?_, (nativeMatch_env_congr reads hn hm hk).2 ha.2⟩
      simpa only [staticWorld, env.Environment.impl.names, bind_ok, hn] using ha.1
  have live : EnvOK entry.t entry.env synthetic.Context.LIVE (rowsAfter g.rows ds) := by
    change EnvOK s.t ev synthetic.Context.LIVE (rowsAfter g.rows ds)
    refine ⟨rows, h.stageLive.tyClosed, h.stageLive.valueClosed, h.stageLive.rhsClosed,
      h.stageLive.resLevel, h.stageLive.ctorFields, ?_, ?_, ?_, ?_,
      (by intro fm hfm; rw [heq] at hfm; exact h.stageLive.declsFlat fm hfm),
      hm ▸ h.stageLive.nameMapFlat, h.stageLive.quotKind⟩
    · intro n d text hd cell reserved
      exact h.stageLive.reservedSafe n d text hd (by simpa only [hn] using cell) reserved
    · intro text n reserved resolves
      have same : synthetic.resolve ev synthetic.Context.LIVE text =
          synthetic.resolve s.env synthetic.Context.LIVE text := by
        unfold synthetic.resolve
        simp only [env.Environment.impl.name_map, hm]
      rw [hn]
      exact h.stageLive.reservedNamed text n reserved (same.symm.trans resolves)
    · simpa only [hn] using h.stageLive.rowsNamed
    · simpa only [hn] using h.stageLive.namesWF
  refine ⟨active, ?_, ?_⟩
  · refine ⟨h.arenas.trans extend, ArenasExtend.refl _, ?_, phys, ?_, journal, ?_,
      ?_, ?_, live, h.marks.views.current, h.marks.views.localMap.1,
      store, holder h.holder, storeInvariant, cache⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro r hr
      obtain ⟨n, raw, present, den⟩ := h.rowsForward r hr
      exact ⟨n, raw, present, den.mono extend⟩
    · exact ⟨holder h.caches.baseHolder, by dsimp only [entry]; rw [heq]; exact h.caches.constant⟩
    · simpa only [entry, hn] using h.stageRows
    · simpa only [DeclFacts, entry, hn] using h.stageFacts
  · have route := SpellingRouteTotal.idle h.marks.views.current h.marks.views.localMap.1
    simpa only [entry, hn] using cached_context_names_in h.context hp.envRows hp.keys.tables total route

/-- Discarding the declaration save changes only declaration-map bookkeeping. -/
private theorem discard_decls_name_arenas {ev ev' : env.Environment} {saved : env.SavedDecls}
    (h : env.Environment.discard_decls ev saved = .ok ev') : ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys := by
  unfold env.Environment.discard_decls at h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  · simp only [core.mem.drop, bind_ok] at h
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩

/-- m3-inductive §1.5: an auxiliary refusal commits the inner journal and restores the outer failure flag, in the special
case where every name of the expanded block is fresh. No kernel check establishes that freshness for the auxiliary
formers and constructors, and a collision of one with an installed row is itself a refusal of this callback; the route's
refusal frame uses `with_saved_decls_gen_aux_reply_refusal_frame`, not this lemma. -/
private theorem with_saved_decls_gen_aux_reply_refused {s₀ s s' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {reply : DeclMapReply} {err : error_ast.Error error.Diagnostic}
    {cap' : inductive.generate_nested.closure_1}
    (hstage : BlockStageInv s₀ k g ctr ds s checks)
    (hnst : NestedWF nst s) (hwf : BlockInputsWF s inds.val ctors.val)
    (haux : ∀ n ∈ aux.val, n.val < arenaLen s.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ nst.inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ nst.ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ aux.val, FreshOfAccepted k s n))
    (hreply : ArcReplyOK s.env.decls reply)
    (hcall : withSavedDeclsGenAuxReply reply s (checks, nst, inds, ctors, aux, recmap) =
      .ok (.Err err, s', cap')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK cap'.1 s'.t.scope s'.env.names := by
  unfold withSavedDeclsGenAuxReply at hcall
  dsimp only at hcall
  obtain ⟨⟨saved, ev⟩, hsave, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨verdict, mid, outStore⟩, hauxRun, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases verdict with
  | Ok val =>
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | Err auxErr =>
    obtain ⟨ev', hdiscard, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨act, entryStage, _⟩ := hstage.open_save hreply hsave
    have henv := save_decls_reply_environment hreply hsave
    have names : ev.names = s.env.names := by rw [henv]
    have keys : ev.name_keys = s.env.name_keys := by rw [henv]
    have nest : NestedWF nst { s with env := ev, transaction_failed := true } := by
      exact ⟨hnst.terms, hnst.noLocalNames, by simpa only [names] using hnst.ps,
        by simpa only [names] using hnst.inds, by simpa only [names] using hnst.indNames,
        by simpa only [names] using hnst.ctors, by simpa only [names] using hnst.mappingNames,
        by simpa only [names] using hnst.ctorMapping, by simpa only [names] using hnst.skipNames⟩
    have fresh' : (∀ ind ∈ nst.inds.val, FreshOfAccepted k
          { s with env := ev, transaction_failed := true } ind.d.«name») ∧
        (∀ c ∈ nst.ctors.val, FreshOfAccepted k
          { s with env := ev, transaction_failed := true } c.d.«name») ∧
        (∀ n ∈ aux.val, FreshOfAccepted k { s with env := ev, transaction_failed := true } n) := by
      simpa only [FreshOfAccepted, DenotesName, keys] using hfresh
    obtain ⟨core, _, store, _⟩ := generate_auxiliary_sim
      (s₂ := mid) (checks' := outStore) (inds := inds) (ctors := ctors)
      (auxrecnames := alloc.vec.Vec.deref aux) (recmap := alloc.vec.Vec.deref recmap)
      act entryStage.failCore
      (ContextWellFormed.of_cached entryStage.context) entryStage.store nest
      (by simpa only [BlockInputsWF, names] using hwf)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val, names] using haux)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val, names] using hrm) (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using fresh') hauxRun
    have old := discard_decls_err hstage.phys.unleased.1 hstage.failCore act core hdiscard
    obtain ⟨outNames, outKeys⟩ := discard_decls_name_arenas hdiscard
    have grow : ArenasExtend s mid := by
      have fromEntry := core.2.1
      dsimp only [ArenasExtend, NamesPrefix] at fromEntry ⊢
      simpa only [names, keys] using fromEntry
    refine ⟨?_, old, ?_⟩
    · dsimp only [ArenasExtend, NamesPrefix] at grow ⊢
      simpa only [outNames, outKeys] using grow
    · simpa only [outNames] using store




/-- m3-inductive §1.4 and §2.4: `stage_store` over a store that is a `StoreInv` at a world `W` which the target
world extends whenever the store's generation is kept, gives a `StoreInv` at the target world, keeping the ghost and
local context at a kept generation and starting from `Ghost.init` at a new one. -/
theorem storeInv_stage_store {W' : Layered.Nbe.World} {ev : env.Environment} {ctx : synthetic.Context}
    {inp : parse.Input} {checks st' rest : nbe.Store}
    (h : ∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks ev ∧
      ((checks.generation = none ∨ checks.generation = some ctx.generation) → Layered.Nbe.WorldExtends W W'))
    (hsel : parse.Input.stage_store inp checks ctx = .ok (st', rest))
    (native : Layered.Nbe.Physical.NativeOK W' ⟨st', ev⟩)
    (nativeOld : synthetic.Context.impl.known ctx = .ok checks.verdict_known →
      Layered.Nbe.Physical.NativeOK W' ⟨checks, ev⟩) :
    ∃ (W : Layered.Nbe.World) (G G' : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks ev ∧ Layered.Nbe.Physical.StoreInv W' G' st' ev ∧
      ((G' = G ∧ st'.context = checks.context) ∨
        (G' = Layered.Nbe.Physical.Ghost.init ∧ st'.context = 0#u32)) := by
  obtain ⟨W, G, hs, hX⟩ := h
  by_cases kept : checks.generation = none ∨ checks.generation = some ctx.generation
  · obtain ⟨G', hinv, hcase⟩ := stage_store_inv (hX kept) hs hsel native nativeOld
    exact ⟨W, G, G', hs, hinv, hcase⟩
  · cases hg : checks.generation with
    | none => exact (kept (.inl hg)).elim
    | some g₀ =>
      have hne : g₀ ≠ ctx.generation := fun e => kept (.inr (e ▸ hg))
      obtain ⟨hinv, hzero⟩ := stage_store_inv_reset hg hne hsel native nativeOld
      exact ⟨W, G, _, hs, hinv, .inr ⟨rfl, hzero⟩⟩

/-- m3-inductive §2.4: the handoff of the stage invariant's checker store to the next stage's `stage_store`, at the
static world of the current input. -/
theorem BlockStageInv.stage_store_inv {s cur inp : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks st' rest : nbe.Store} {kn : nbe.Known}
    (h : BlockStageInv s k g ctr ds cur checks)
    (hkn : nbe.Known.new cur.env cur.context = .ok kn)
    (hsel : parse.Input.stage_store inp checks cur.context = .ok (st', rest))
    (native : Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨st', cur.env⟩)
    (nativeOld : synthetic.Context.impl.known cur.context = .ok checks.verdict_known →
      Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨checks, cur.env⟩) :
    ∃ (W : Layered.Nbe.World) (G G' : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
      Layered.Nbe.Physical.StoreInv (staticWorld cur.t cur.env cur.context kn) G' st' cur.env ∧
      ((G' = G ∧ st'.context = checks.context) ∨
        (G' = Layered.Nbe.Physical.Ghost.init ∧ st'.context = 0#u32)) := by
  obtain ⟨W, G, hs, hX⟩ := h.storeInv
  exact storeInv_stage_store ⟨W, G, hs, fun kept => hX kept kn hkn⟩ hsel native nativeOld

/-- m3-inductive §2.4 with §1.5: the same handoff inside `with_saved_decls`. -/
theorem BlockStageInvDuringSave.stage_store_inv {s₀ s s₁ cur inp : parse.Input} {saved : env.SavedDecls}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks st' rest : nbe.Store} {kn : nbe.Known}
    (h : BlockStageInvDuringSave s₀ s saved k g ctr s₁ ds cur checks)
    (hkn : nbe.Known.new cur.env cur.context = .ok kn)
    (hsel : parse.Input.stage_store inp checks cur.context = .ok (st', rest))
    (native : Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨st', cur.env⟩)
    (nativeOld : synthetic.Context.impl.known cur.context = .ok checks.verdict_known →
      Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨checks, cur.env⟩) :
    ∃ (W : Layered.Nbe.World) (G G' : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
      Layered.Nbe.Physical.StoreInv (staticWorld cur.t cur.env cur.context kn) G' st' cur.env ∧
      ((G' = G ∧ st'.context = checks.context) ∨
        (G' = Layered.Nbe.Physical.Ghost.init ∧ st'.context = 0#u32)) := by
  obtain ⟨W, G, hs, hX⟩ := h.storeInv
  exact storeInv_stage_store ⟨W, G, hs, fun kept => hX kept kn hkn⟩ hsel native nativeOld

/-- m3-inductive §2.4, N4: between `Nested::new_template` and the rewind at `inductive.rs:2513`, template constants
carry names counted down from `u32::MAX`, so only the name-blind half holds: the terms grew from `cur₀`'s by a
prefix and are physically well formed, the scratch store reads only those terms, and nothing but the term store
changed. Private to the proof of `check_zero_rank_restores_stage`. -/
private structure BlockTemplateWindow (cur₀ cur : parse.Input) (scratch : nbe.Store) : Prop where
  termsPrefix : TermsPrefix cur₀.t cur.t
  metaKept : TermsMetaKept cur₀.t cur.t
  terms : TermsPhysOK cur.t
  storeTerms : StoreTermsIn scratch cur.t.scope
  rest : cur = { cur₀ with t := cur.t }

/-- m3-inductive §2.4, N4: `check_zero_rank` takes a checkpoint, runs the template groups in the name-blind window
and rewinds the term store to the checkpoint on `Ok` and on `Err`: only the term store differs, its arenas are those
of the input in both directions, and the stage invariant of the input holds again (its physical baseline is the
stage's row map at N4 entry; the checker store's holder is restored against the rewound terms). The nested state's
terms, the distinct mapping keys and the result level come from N1–N3. -/
theorem check_zero_rank_restores_stage {s cur cur' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks : nbe.Store} {nst : inductive.Nested} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : BlockStageInv s k g ctr ds cur checks)
    (hnst : NestedTermsWF nst cur.t) (hnd : (nst.mapping.val.map Prod.fst).Nodup)
    (hres : result.val < arenaLen cur.t.u.levels)
    (hcall : inductive.Nested.check_zero_rank nst cur result = .ok (r, cur')) :
    cur' = { cur with t := cur'.t } ∧ ArenasExtend cur cur' ∧ ArenasExtend cur' cur ∧
      BlockStageInv s k g ctr ds cur' checks := by
  sorry

/-- m3-inductive §2.2 N4 and §2.4: rewinding the template terms restores the physical stage. -/
theorem check_zero_rank_restores_stage_phys {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store} {nst : inductive.Nested} {res : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hstage : BlockStagePhys s₀ k g ctr ds s checks)
    (hnst : NestedTermsWF nst s.t) (hnd : (nst.mapping.val.map Prod.fst).Nodup)
    (hres : res.val < arenaLen s.t.u.levels)
    (hcall : inductive.Nested.check_zero_rank nst s res = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ ArenasExtend s' s ∧
      BlockStagePhys s₀ k g ctr ds s' checks := by
  obtain ⟨shape, grow, back, phys, _, _⟩ :=
    check_zero_rank_frame hstage.failCore hstage.phys hnst hnd hres hcall
  have sameNames : s'.env.names = s.env.names := by rw [shape]
  have len := arenaLen_le_of_extends hstage.phys.terms.store.terms.store.packed
    phys.terms.store.terms.store.packed grow.2.2.1.packed
  have store : StorePhysOK checks s'.t.scope s'.env.names := by
    rw [sameNames]
    exact ⟨hstage.store.termsIn.mono len, hstage.store.names⟩
  exact ⟨shape, grow, back, hstage.of_terms_growth phys shape grow store⟩


/-! ### Flat/nested generation and the body-level `save_decls` chain (§§2.4–2.6) -/

/-- S7.3a `declare_inductives`: installs the checked inductive formers into `s.env` while
preserving `ArenasExtend` and `IndFailCore`.

Route: induct through the insertion loop with `env_insert_rows`/`env_insert_err`, carrying `IndFailCore` on both
verdicts. -/
theorem declare_inductives_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind ∧
      FreshOfAccepted k s ind.d.«name»)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.declare_inductives s inds recursive result indexLevels = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- S7.3a `declare_constructors`: installs the checked constructors into `s.env` while
preserving `ArenasExtend` and `IndFailCore`.

Route: induct through the insertion loop with `env_insert_rows`/`env_insert_err`, carrying `IndFailCore` on both
verdicts. -/
theorem declare_constructors_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn s.t c ∧ CtorNamesIn (arenaLen s.env.names) c ∧
      FreshOfAccepted k s c.d.«name»)
    (hcall : inductive.declare_constructors s ctors np = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- S7.3b `generate_inner`: chains S2–S6 (`check_type_formers`, `declare_checked_inductives`,
`check_ctors`, `eliminates_only_into_prop`, `recursor_declarations`) for an ordinary block. -/
theorem generate_inner_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : ∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name»)
    (hcall : inductive.generate_inner s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    ∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels := by
  sorry

/-- Flat recursor generation (`inductive.generate`, S2–S6, pure source via `HasTransfer`): wraps
`generate_inner_phys_frame`, `declare_constructors_frame`, `without_rules_spec`,
`check_computation_rules_phys_frame`, and `install_rules_frame`, preserving `ArenasExtend` and
`IndFailCore`. -/
theorem inductive_generate_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s n))
    (hcall : inductive.generate s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- During-save variant of `generate_inner_phys_frame` under `SavedDeclsActive` (reused by
`generate_auxiliary_sim` inside `with_saved_decls`). -/
theorem generate_inner_during_save_phys_frame {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₁)
    (hctx : ContextWellFormed s₁)
    (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (hwf : BlockInputsWF s₁ inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s₁.env.names)
    (hfresh : ∀ ind ∈ inds.val, FreshOfAccepted k s₁ ind.d.«name»)
    (hcall : inductive.generate_inner s₁ checks inds ctors recnames = .ok (r, s₂, checks')) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂ ∧
    ContextWellFormed s₂ ∧
    StorePhysOK checks' s₂.t.scope s₂.env.names ∧
    ∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s₂.env.names) d ∧ DeclHandlesIn s₂.t d) ∧
      res.val < arenaLen s₂.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s₂.t.u.levels := by
  sorry

/-- During-save variant of `inductive_generate_phys_frame` under `SavedDeclsActive` (reused by
`generate_auxiliary_sim` inside `with_saved_decls`). -/
theorem inductive_generate_during_save_phys_frame {s₀ s s₁ s₂ : parse.Input}
    {saved : env.SavedDecls} {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₁)
    (hctx : ContextWellFormed s₁)
    (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (hwf : BlockInputsWF s₁ inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s₁.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s₁ ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s₁ c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s₁ n))
    (hcall : inductive.generate s₁ checks inds ctors recnames = .ok (r, s₂, checks')) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂ ∧
    ContextWellFormed s₂ ∧
    StorePhysOK checks' s₂.t.scope s₂.env.names ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s₂.env.names) d ∧ DeclHandlesIn s₂.t d) ∧
      res.val < arenaLen s₂.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s₂.t.u.levels) := by
  sorry

section

open Leap.Refinement.Fixpoint

/-- A returning insertion pass extends the row model at undeclared names. -/
private def InsertedRows (rows : U32 → Option env.Decl) (out : env.Environment) : Prop :=
  ∃ rows', EnvRows out rows' ∧ ∀ n d, rows n = some d → rows' n = some d

private theorem InsertedRows.trans {a b : U32 → Option env.Decl} {ev : env.Environment}
    (keep : ∀ n d, a n = some d → b n = some d) (h : InsertedRows b ev) : InsertedRows a ev := by
  obtain ⟨rows, table, retained⟩ := h
  exact ⟨rows, table, fun n d hit => retained n d (keep n d hit)⟩

private theorem insert_decl_existing_rows {inp out : parse.Input} {d : env.Decl} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (table : EnvRows inp.env rows) (run : parse.Input.insert_decl inp d = .ok (r, out)) :
    InsertedRows rows out.env := by
  cases r with
  | Err err =>
    unfold parse.Input.insert_decl parse.Input.insert_decl_arc at run
    simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at run
    obtain ⟨⟨verdict, ev⟩, inserted, run⟩ := bind_eq_ok run
    cases verdict with
    | Err e =>
      cases Result.ok_injective run
      have unchanged := env_insert_err (d := d) (by
        unfold env.Environment.insert
        simpa only [lift, alloc.sync.Arc.new, bind_ok] using inserted)
      exact ⟨rows, unchanged.symm ▸ table, fun _ _ h => h⟩
    | Ok u =>
      obtain ⟨b, _, run⟩ := bind_eq_ok run
      cases b
      · cases Result.ok_injective run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
  | Ok u =>
    cases u
    obtain ⟨absent, table', _⟩ := env_insert_rows table (insert_decl_env run)
    refine ⟨_, table', fun n row found => ?_⟩
    have ne : n ≠ d.name := by intro eq; rw [eq, absent] at found; cases found
    simpa only [Function.update_of_ne ne] using found

private theorem declare_formers_existing_rows_loop (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (rec : Bool) (res : U32) :
    ∀ iter inp out rows, EnvRows inp.env rows →
      inductive.declare_checked_inductives_loop inds ctors names iter inp rec res = .ok out →
      InsertedRows rows (match out with | .inl out => out.env | .inr out => out.2.env) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out rows table run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rows, table, fun _ _ h => h⟩
  | some member =>
    obtain ⟨i, index⟩ := member
    iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨branch, hbranch, run⟩ := bind_eq_ok run
    split at hbranch
    · obtain ⟨_, _, hbranch⟩ := bind_eq_ok hbranch
      cases Result.ok_injective hbranch
      cases Result.ok_injective run
      exact ⟨rows, table, fun _ _ h => h⟩
    · iterate 7 obtain ⟨_, _, hbranch⟩ := bind_eq_ok hbranch
      obtain ⟨⟨verdict, nxt⟩, inserted, hbranch⟩ := bind_eq_ok hbranch
      cases verdict with
      | Err e =>
        cases Result.ok_injective hbranch
        cases Result.ok_injective run
        exact insert_decl_existing_rows table inserted
      | Ok u =>
        cases Result.ok_injective hbranch
        obtain ⟨rows', table', retained⟩ := insert_decl_existing_rows table inserted
        exact InsertedRows.trans retained (ih _ _ _ _ table' run)

private theorem declare_formers_existing_rows {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names idx : Slice U32} {rec : Bool} {res : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl}
    (table : EnvRows inp.env rows)
    (h : inductive.declare_checked_inductives inp inds ctors names rec res idx = .ok (r, out)) :
    InsertedRows rows out.env := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨opt, _, h⟩ := bind_eq_ok h
  cases opt with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rows, table, fun _ _ h => h⟩
  | some lv =>
    iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨branch, step, h⟩ := bind_eq_ok h
    have keep := declare_formers_existing_rows_loop _ _ _ _ _ _ _ _ _ table step
    cases branch <;> cases Result.ok_injective h <;> exact keep

private theorem declare_ctors_existing_rows_loop (np : Usize) :
    ∀ iter inp out r rows, EnvRows inp.env rows →
      inductive.declare_constructors_loop iter inp np = .ok (r, out) → InsertedRows rows out.env := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp out r rows table run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rows, table, fun _ _ h => h⟩
  | some ctor =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨verdict, nxt⟩, inserted, run⟩ := bind_eq_ok run
    cases verdict with
    | Err e =>
      cases Result.ok_injective run
      exact insert_decl_existing_rows table inserted
    | Ok u =>
      obtain ⟨rs, newTable, keep⟩ := insert_decl_existing_rows table inserted
      exact InsertedRows.trans keep (ih _ _ _ _ _ newTable run)

private theorem declare_ctors_existing_rows {inp out : parse.Input} {ctors : Slice inductive.Ctor}
    {np : Usize} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl}
    (table : EnvRows inp.env rows) (h : inductive.declare_constructors inp ctors np = .ok (r, out)) :
    InsertedRows rows out.env := by
  unfold inductive.declare_constructors at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact declare_ctors_existing_rows_loop _ _ _ _ _ _ table h

private theorem declare_rows_existing_rows_loop :
    ∀ iter inp out r rows, EnvRows inp.env rows →
      inductive.declare_loop iter inp = .ok (r, out) → InsertedRows rows out.env := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp out r rows table run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rows, table, fun _ _ h => h⟩
  | some d =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨verdict, next⟩, inserted, run⟩ := bind_eq_ok run
    cases verdict with
    | Err e =>
      cases Result.ok_injective run
      exact insert_decl_existing_rows table inserted
    | Ok u =>
      obtain ⟨rs, newTable, keep⟩ := insert_decl_existing_rows table inserted
      exact InsertedRows.trans keep (ih _ _ _ _ _ newTable run)

private theorem declare_rows_existing_rows {inp out : parse.Input} {recs : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {rows : U32 → Option env.Decl}
    (table : EnvRows inp.env rows) (run : inductive.declare inp recs = .ok (r, out)) :
    InsertedRows rows out.env := by
  unfold inductive.declare at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  exact declare_rows_existing_rows_loop _ _ _ _ _ table run

private theorem declare_rows_new_names {inp out : parse.Input} {recs : Slice env.Decl}
    {rows : U32 → Option env.Decl} (table : EnvRows inp.env rows)
    (run : inductive.declare inp recs = .ok (.Ok (), out)) :
    ∀ n d, rows n = some d → n ∉ recs.val.map (·.name) := by
  unfold inductive.declare at run
  obtain ⟨iter, hi, run⟩ := bind_eq_ok run
  have rest : sliceRest iter = recs.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hi
    cases Result.ok_injective hi
    simp [sliceRest]
  rw [← rest]
  exact (declare_loop_frame _ _ _ run rfl _ table).2.2.2.2.2.2

private theorem computation_rule_env {inp out : parse.Input} {checks checks' : nbe.Store}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_recursor_rules inp checks d = .ok (r, out, checks')) :
    out.env = inp.env := by
  unfold inductive.check_recursor_rules at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem computation_rules_env_loop :
    ∀ iter inp checks out checks' r, inductive.check_computation_rules_loop iter inp checks =
      .ok (r, out, checks') → out.env = inp.env := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih iter inp checks out checks' r run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    rfl
  | some d =>
    obtain ⟨⟨verdict, next, nextChecks⟩, hcheck, run⟩ := bind_eq_ok run
    have stays := computation_rule_env hcheck
    cases verdict with
    | Err e =>
      cases Result.ok_injective run
      exact stays
    | Ok u => exact (ih _ _ _ _ _ _ run).trans stays

private theorem computation_rules_env {inp out : parse.Input} {checks checks' : nbe.Store}
    {rows : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_computation_rules inp checks rows = .ok (r, out, checks')) :
    out.env = inp.env := by
  unfold inductive.check_computation_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact computation_rules_env_loop _ _ _ _ _ _ h

private theorem install_rules_lookup_loop (n : U32) (row : env.Decl) :
    ∀ iter inp out rows, EnvRows inp.env rows → rows n = some row →
      n ∉ (sliceRest iter).map (·.name) →
      inductive.install_rules_loop iter inp = .ok out →
      lookupDeclInMap out.env.decls n = .ok (some row) := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out rows table present notWritten run
  obtain ⟨⟨o, iter'⟩, hi, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest hi
  cases o with
  | none =>
    cases Result.ok_injective run
    exact (table.map n).trans (congrArg Result.ok present)
  | some d =>
    have remaining : sliceRest iter = d :: sliceRest iter' := by
      cases hrest : sliceRest iter with
      | nil => simp [hrest] at head
      | cons x xs =>
        rw [hrest] at head tail
        cases Option.some.inj head
        exact congrArg (List.cons d) tail.symm
    simp only [remaining, List.map_cons, List.mem_cons, not_or] at notWritten
    obtain ⟨cloned, copy, run⟩ := bind_eq_ok run
    have eq := decl_clone_eq copy
    subst cloned
    obtain ⟨next, replace, run⟩ := bind_eq_ok run
    have step := (replace_rows table replace).1
    exact ih _ _ _ _ step (by simpa only [Function.update_of_ne notWritten.1] using present) notWritten.2 run

private theorem install_rules_lookup {inp out : parse.Input} {checks checks' : nbe.Store}
    {recs : Slice env.Decl} {rows : U32 → Option env.Decl} {n : U32} {row : env.Decl}
    (table : EnvRows inp.env rows) (present : rows n = some row)
    (notWritten : n ∉ recs.val.map (·.name))
    (h : inductive.install_rules inp checks recs = .ok (out, checks')) :
    lookupDeclInMap out.env.decls n = .ok (some row) := by
  unfold inductive.install_rules at h
  obtain ⟨iter, hi, h⟩ := bind_eq_ok h
  have rest : sliceRest iter = recs.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hi
    cases Result.ok_injective hi
    simp [sliceRest]
  obtain ⟨_, call, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact install_rules_lookup_loop _ _ _ _ _ _ table present (rest.symm ▸ notWritten) call

private theorem generate_inner_existing_lookup {inp out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} (table : EnvRows inp.env rows)
    (h : inductive.generate_inner inp checks inds ctors recnames = .ok (r, out, checks')) :
    ∀ n d, rows n = some d → lookupDeclInMap out.env.decls n = .ok (some d) := by
  intro n d hit
  unfold inductive.generate_inner at h
  iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨checked, _, _⟩, _, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨terms1, _⟩, _, h⟩ := bind_eq_ok h
  cases checked with
  | Err err =>
    cases Result.ok_injective h
    exact (table.map n).trans (congrArg Result.ok hit)
  | Ok args =>
    obtain ⟨result, indexLevels⟩ := args
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨formers, inp1⟩, declared, h⟩ := bind_eq_ok h
    obtain ⟨rows1, t1, k1⟩ := declare_formers_existing_rows (inp := { inp with t := terms1 }) table declared
    have same1 := k1 n d hit
    cases formers with
    | Err err =>
      cases Result.ok_injective h
      exact (t1.map n).trans (congrArg Result.ok same1)
    | Ok value =>
      iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨checkedCtors, _⟩, _, h⟩ := bind_eq_ok h
      iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨terms2, _⟩, _, h⟩ := bind_eq_ok h
      cases checkedCtors with
      | Err err =>
        cases Result.ok_injective h
        exact (t1.map n).trans (congrArg Result.ok same1)
      | Ok args =>
        obtain ⟨refl, shapes⟩ := args
        obtain ⟨⟨placed, inp2⟩, declared, h⟩ := bind_eq_ok h
        obtain ⟨rows2, t2, k2⟩ := declare_ctors_existing_rows (inp := { inp1 with t := terms2 }) t1 declared
        have same2 := k2 n d same1
        cases placed with
        | Err err =>
          cases Result.ok_injective h
          exact (t2.map n).trans (congrArg Result.ok same2)
        | Ok value =>
          iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨propOnly, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          cases propOnly with
          | Err err =>
            cases Result.ok_injective h
            exact (t2.map n).trans (congrArg Result.ok same2)
          | Ok propFlag =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨_, ev, _, _⟩, fresh, h⟩ := bind_eq_ok h
            have t3 : EnvRows ev rows2 := by
              split at fresh
              · cases Result.ok_injective fresh
                exact t2
              · obtain ⟨⟨_, _⟩, allocated, fresh⟩ := bind_eq_ok fresh
                obtain ⟨_, _, fresh⟩ := bind_eq_ok fresh
                obtain ⟨⟨_, _⟩, _, fresh⟩ := bind_eq_ok fresh
                cases Result.ok_injective fresh
                exact t2.kept (fresh_universe_interns allocated).1
            iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
            iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨generated, _⟩, _, h⟩ := bind_eq_ok h
            obtain ⟨⟨terms4, _⟩, _, h⟩ := bind_eq_ok h
            cases generated with
            | Err err =>
              cases Result.ok_injective h
              exact (t3.map n).trans (congrArg Result.ok same2)
            | Ok generated =>
              iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨deps, _, h⟩ := bind_eq_ok h
              cases deps with
              | Err err =>
                cases Result.ok_injective h
                exact (t3.map n).trans (congrArg Result.ok same2)
              | Ok u =>
                obtain ⟨ruleFree, cleared, h⟩ := bind_eq_ok h
                obtain ⟨⟨placed, inp3⟩, declared, h⟩ := bind_eq_ok h
                obtain ⟨rows3, t4, k3⟩ := declare_rows_existing_rows (inp := { inp2 with t := terms4, env := ev }) t3 declared
                have same3 := k3 n d same2
                cases placed with
                | Err err =>
                  cases Result.ok_injective h
                  exact (t4.map n).trans (congrArg Result.ok same3)
                | Ok u =>
                  cases u
                  have outside : n ∉ (alloc.vec.Vec.deref generated).val.map (·.name) := by
                    have outside := declare_rows_new_names (inp := { inp2 with t := terms4, env := ev }) t3 declared n d same2
                    simp only [vec_deref_val, without_rules_val cleared, List.map_map] at outside ⊢
                    intro member
                    obtain ⟨row, mem, named⟩ := List.mem_map.mp member
                    apply outside
                    refine List.mem_map.mpr ⟨row, mem, ?_⟩
                    change (clearRules row).name = n
                    rw [← named]
                    cases kind : row.kind <;> simp [clearRules, kind]
                  obtain ⟨⟨rules, inp4, _⟩, checked, h⟩ := bind_eq_ok h
                  have sameEnv := computation_rules_env checked
                  have table4 : EnvRows inp4.env rows3 := sameEnv.symm ▸ t4
                  cases rules with
                  | Err err =>
                    cases Result.ok_injective h
                    exact (table4.map n).trans (congrArg Result.ok same3)
                  | Ok u =>
                    obtain ⟨⟨_, _⟩, installed, h⟩ := bind_eq_ok h
                    cases Result.ok_injective h
                    exact install_rules_lookup table4 same3 outside installed

/-- m3-inductive §2.2 N2: the count update and recursor-name allocation preserve the physical
stage. A successful allocation yields the name bounds and freshness of the public restoration names. -/
theorem nested_recursor_names_stage_phys {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store} {nst nst' : inductive.Nested}
    {inds : Slice inductive.Ind} {recnames : Slice U32} {nnested : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (error_ast.Error error.Diagnostic)}
    (hstage : BlockStagePhys s₀ k g ctr ds s checks) (hnst : NestedWF nst s)
    (hinds : ∀ ind ∈ inds.val, IndNamesIn (arenaLen s.env.names) ind)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hcount : inductive.Nested.set_nested_count nst nnested = .ok nst')
    (hcall : inductive.Nested.recursor_names nst' s inds recnames = .ok (r, s')) :
    ArenasExtend s s' ∧ BlockStagePhys s₀ k g ctr ds s' checks ∧
    NestedWF nst' s' ∧ nst'.mapping = nst.mapping ∧
    ∀ aux recmap, r = .Ok (aux, recmap) →
      aux.val = recnames.val ++ recmap.val.map Prod.fst ∧
      (∀ n ∈ aux.val, n.val < arenaLen s'.env.names) ∧
      ∀ p ∈ recmap.val, p.1.val < arenaLen s'.env.names ∧ p.2.val < arenaLen s'.env.names ∧
        FreshOfAccepted k s' p.2 := by
  obtain ⟨shape, values⟩ := setNestedCount hcount
  have nstCount : NestedWF nst' s := by
    have indTerms : ∀ i ∈ nst'.inds.val, IndHandlesIn s.t i := by
      intro i mem
      rw [values, List.mem_map] at mem
      obtain ⟨before, atBefore, rfl⟩ := mem
      exact hnst.terms.inds before atBefore
    have indNames : ∀ i ∈ nst'.inds.val, IndNamesIn (arenaLen s.env.names) i := by
      intro i mem
      rw [values, List.mem_map] at mem
      obtain ⟨before, atBefore, rfl⟩ := mem
      exact hnst.inds before atBefore
    rw [shape] at indTerms indNames ⊢
    exact ⟨{ hnst.terms with inds := indTerms }, hnst.noLocalNames, hnst.ps, indNames,
      hnst.indNames, hnst.ctors, hnst.mappingNames, hnst.ctorMapping, hnst.skipNames⟩
  obtain ⟨grow, phys, bounds⟩ := nested_recursor_names_sim hstage.phys nstCount hinds hrecn hcall
  obtain ⟨_, pass, names⟩ := nestedRecursorNameFrame hcall hstage.phys.keys.tables
    hstage.phys.compactNone hstage.phys.envRows
  have terms := arenaLen_le_of_extends hstage.phys.terms.store.terms.store.packed
    phys.terms.store.terms.store.packed grow.2.2.1.packed
  have levels := arenaLen_le_of_extends hstage.phys.terms.levels.mem phys.terms.levels.mem grow.2.2.2.1
  have stage := hstage.of_input_names phys pass grow
  refine ⟨grow, stage, nstCount.grow_bounds terms levels pass.env.growth.1, by rw [shape], ?_⟩
  intro aux recmap accepted
  obtain ⟨auxBounds, mapBounds⟩ := bounds aux recmap accepted
  obtain ⟨auxValues, absent⟩ := names aux recmap accepted
  refine ⟨auxValues, auxBounds, fun p mem => ⟨(mapBounds p mem).1, (mapBounds p mem).2, ?_⟩⟩
  intro row member denotes
  obtain ⟨n, raw, present, rowDenotes⟩ := stage.rowsForward row member
  have equal := DenotesName.inj phys.keys denotes rowDenotes.name
  have key := equal.trans (phys.envRows.names n raw present)
  change rowsAfter g.rows ds n = some raw at present
  rw [← key, absent p mem] at present
  cases present

private theorem generate_existing_lookup {inp out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} (table : EnvRows inp.env rows)
    (h : inductive.generate inp checks inds ctors recnames = .ok (r, out, checks')) :
    ∀ n d, rows n = some d → lookupDeclInMap out.env.decls n = .ok (some d) := by
  unfold inductive.generate at h
  obtain ⟨⟨_, _, _⟩, inner, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact generate_inner_existing_lookup table inner

/-- Auxiliary generation inserts without overwriting entry rows. Its rule installation
only replaces recursor rows inserted by its own successful declaration pass. -/
private theorem generate_auxiliary_existing_lookup {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {checks checks' : nbe.Store} {g : RepGhost} {ctr : Nat}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {aux : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved ⟨[], [], false⟩ g ctr s₁ s₁)
    (hctx : ContextWellFormed s₁) (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (phys : RepPhysFailedDuringSave s saved s₁ rows) (hnst : NestedWF nst s₁)
    (haux : ∀ n ∈ aux.val, n.val < arenaLen s₁.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s₁.env.names ∧ p.2.val < arenaLen s₁.env.names)
    (run : inductive.generate_auxiliary s₁ checks nst inds ctors aux recmap = .ok (r, s₂, checks')) :
    ∀ n d, rows n = some d → lookupDeclInMap s₂.env.decls n = .ok (some d) := by
  intro n d hit
  unfold inductive.generate_auxiliary at run
  obtain ⟨⟨generated, mid, middleStore⟩, hgen, run⟩ := bind_eq_ok run
  have kept := generate_existing_lookup phys.envRows hgen n d hit
  obtain ⟨mapped, hmap, run⟩ := bind_eq_ok run
  unfold core.result.Result.map_err at hmap
  cases generated with
  | Err err =>
    obtain ⟨_, _, hmap⟩ := bind_eq_ok hmap
    cases Result.ok_injective hmap
    cases Result.ok_injective run
    exact kept
  | Ok val =>
    cases Result.ok_injective hmap
    obtain ⟨recs, rec, refl, res, idx⟩ := val
    have wellformed : BlockInputsWF s₁ (alloc.vec.Vec.deref nst.inds).val
        (alloc.vec.Vec.deref nst.ctors).val := by
      simpa only [vec_deref_val] using
        (show BlockInputsWF s₁ nst.inds.val nst.ctors.val from
          ⟨fun i hi => ⟨hnst.terms.inds i hi, hnst.inds i hi⟩,
           fun c hc => ⟨hnst.terms.ctors c hc, hnst.ctors c hc⟩⟩)
    have fresh {nm : U32} : FreshOfAccepted ⟨[], [], false⟩ s₁ nm := by
      intro r hr
      simp [Model.allRows] at hr
    obtain ⟨midCore, _, _, success⟩ := inductive_generate_during_save_phys_frame
      hact hcore hctx hstore wellformed haux ⟨fun _ _ => fresh, fun _ _ => fresh, fun _ _ => fresh⟩ hgen
    obtain ⟨recsIn, resIn, idxIn⟩ := success _ _ _ _ _ rfl
    have grow := midCore.2.1
    obtain ⟨midRows, midPhys, _, _, _⟩ := midCore.2.2.2
    have termLe : termLen s₁.t.scope ≤ termLen mid.t.scope :=
      arenaLen_le_of_extends phys.terms.store.terms.store.packed midPhys.terms.store.terms.store.packed grow.2.2.1.packed
    have levelLe := arenaLen_le_of_extends phys.terms.levels.mem midPhys.terms.levels.mem grow.2.2.2.1
    have nameLe := arenaLen_le_of_extends phys.keys.tables.1 midPhys.keys.tables.1 grow.2.2.2.2.1
    have nestedMid := hnst.grow_bounds termLe levelLe nameLe
    obtain ⟨⟨container, checked⟩, hlevels, run⟩ := bind_eq_ok run
    obtain ⟨shape, hx, checkPhys⟩ := nested_check_container_levels_sim
      midPhys.termsOnly midPhys.envRows midPhys.envHandles midPhys.envNames nestedMid resIn
      (by simpa only [vec_deref_val] using idxIn) hlevels
    have sameEnv : checked.env = mid.env := by rw [shape]
    cases container with
    | Err e =>
      cases Result.ok_injective run
      simpa only [sameEnv] using kept
    | Ok value =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨restored, final⟩, restoredCall, run⟩ := bind_eq_ok run
      have termLe' : termLen mid.t.scope ≤ termLen checked.t.scope :=
        arenaLen_le_of_extends midPhys.terms.store.terms.store.packed
          checkPhys.terms.store.terms.store.packed hx.2.2.1.packed
      have levelLe' := arenaLen_le_of_extends midPhys.terms.levels.mem checkPhys.terms.levels.mem hx.2.2.2.1
      have nameLe' : arenaLen mid.env.names ≤ arenaLen checked.env.names := by rw [sameEnv]
      have nestedChecked := nestedMid.grow_bounds termLe' levelLe' nameLe'
      have recmapIn : ∀ p ∈ recmap.val,
          p.1.val < arenaLen checked.env.names ∧ p.2.val < arenaLen checked.env.names :=
        fun p hp => ⟨(hrm p hp).1.trans_le (nameLe.trans nameLe'), (hrm p hp).2.trans_le (nameLe.trans nameLe')⟩
      have recsChecked : ∀ row ∈ recs.val,
          DeclHandlesIn checked.t row ∧ DeclNamesIn (arenaLen checked.env.names) row :=
        fun row hp => ⟨DeclHandlesIn.grow_bounds termLe' levelLe' (recsIn row hp).2,
          DeclNamesIn.grow_bound nameLe' (recsIn row hp).1⟩
      obtain ⟨finalFields, _, _, _⟩ :=
        nested_restore_recursors_sim checkPhys nestedChecked recmapIn recsChecked restoredCall
      have finalEnv : final.env = mid.env := by rw [finalFields]; exact sameEnv
      obtain ⟨verdict, mapError, run⟩ := bind_eq_ok run
      cases verdict <;> cases Result.ok_injective run <;> simpa only [finalEnv] using kept

/-- Restoring the save changes the declaration map and its bookkeeping. -/
private theorem restore_decls_environment {ev ev' : env.Environment}
    {saved : env.SavedDecls} {s : parse.Input}
    (mode : SavedDeclsMode s saved ev)
    (h : env.Environment.restore_decls ev saved = .ok ev') :
    ev' = { ev with
      decls := ev'.decls
      checking_cache := none
      decls_ledger := ev'.decls_ledger
      saved_decls_undo := ev'.saved_decls_undo } ∧
    (ev'.decls.flat = ev.decls.flat ∨ ev'.decls = s.env.decls) := by
  unfold env.Environment.restore_decls at h
  split at h
  · simp only [lift, alloc.sync.Arc.make_mut, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rolled, rollback, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, .inl (Leap.Image.map_rollback_flat rollback)⟩
  · rename_i map eq
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have savedMode := mode.2
    rw [eq] at savedMode
    exact ⟨rfl, .inr savedMode.2.1⟩

/-- On a successful callback, restoring the declaration snapshot returns the row map of the
entry stage. The following refresh uses those rows to rebuild the cached context. -/
private theorem BlockStagePhys.restore_saved {s₀ s entry mid out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks checks' : nbe.Store}
    {saved : env.SavedDecls} {restored : env.Environment} {rows : U32 → Option env.Decl}
    (hstage : BlockStagePhys s₀ k g ctr ds s checks)
    (hact : SavedDeclsActive s saved entry)
    (entryShape : entry = { s with env := entry.env, transaction_failed := true })
    (entryWritten : entry.env.written = s.env.written)
    (outer : OuterMarksUntouched entry mid) (hphys : RepPhysFailedDuringSave s saved mid rows)
    (hjournal : EnvJournaledDuringSave s saved g mid.env)
    (grow : ArenasExtend entry mid)
    (ctx : ContextWellFormed mid)
    (store : StorePhysOK checks' mid.t.scope mid.env.names)
    (hrestore : env.Environment.restore_decls mid.env saved = .ok restored)
    (hrefresh : parse.views.Input.refresh_context
      { mid with env := restored, transaction_failed := s.transaction_failed } false = .ok out) :
    ArenasExtend s out ∧ BlockStagePhys s₀ k g ctr ds out checks' := by
  obtain ⟨table, journal, noSaves, noHolders, names, keys, written, namesLedger, compact⟩ :=
    restore_decls_ok (g := { g with rows := rowsAfter g.rows ds }) hstage.phys.unleased.1
      hstage.phys.envRows hstage.marks.journaled hact hphys hjournal hrestore
  obtain ⟨envShape, flatOr⟩ := restore_decls_environment hphys.saveMode hrestore
  have nameMap : restored.name_map = mid.env.name_map := by rw [envShape]
  have nameIntern : restored.name_intern = mid.env.name_intern := by rw [envShape]
  have outShape := (refresh_context_progress hrefresh).1
  have outTerms : out.t = mid.t := by rw [outShape]
  have outEnv : out.env = restored := by rw [outShape]
  have extend : ArenasExtend s out := by
    change ArenasExtend entry mid at grow
    unfold ArenasExtend NamesPrefix at grow ⊢
    rw [outTerms, outEnv, names, keys]
    obtain ⟨_, _, ts, ns, ks, _⟩ := hact
    simpa only [ts, ns, ks] using grow
  have namesLe := arenaLen_le_of_extends hstage.phys.keys.tables.1 hphys.keys.tables.1 (by
    rw [← names, ← outEnv]
    exact extend.2.2.2.2.1)
  have outKeys : NameKeysOK out.env := by
    rw [outEnv]
    exact Layered.Session.NameKeysOK.congr_names hphys.keys names nameMap keys nameIntern
  have termsLe := arenaLen_le_of_extends hstage.phys.terms.store.terms.store.packed
    hphys.terms.store.terms.store.packed (by rw [← outTerms]; exact extend.2.2.1.packed)
  have levelsLe := arenaLen_le_of_extends hstage.phys.terms.levels.mem hphys.terms.levels.mem
    (by rw [← outTerms]; exact extend.2.2.2.1)
  have unpacked : InputUnpacked out := by
    have restoredFlat : restored.decls.flat = none := by
      rcases flatOr with eq | eq
      · rw [eq]
        exact hphys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
      · rw [eq]
        exact hstage.phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold InputUnpacked at *
    rw [outTerms, outEnv, names, keys, nameMap, nameIntern, restoredFlat]
    exact ⟨hphys.unpacked.1, hphys.unpacked.2.1, hphys.unpacked.2.2.1, hphys.unpacked.2.2.2.1,
      hphys.unpacked.2.2.2.2.1, hphys.unpacked.2.2.2.2.2.1, hphys.unpacked.2.2.2.2.2.2.1,
      hphys.unpacked.2.2.2.2.2.2.2.1, hphys.unpacked.2.2.2.2.2.2.2.2.1,
      hphys.unpacked.2.2.2.2.2.2.2.2.2.1, hphys.unpacked.2.2.2.2.2.2.2.2.2.2.1,
      hphys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1, hphys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
  have physical : RepPhysFailed out (rowsAfter g.rows ds) := by
    refine ⟨outEnv.symm ▸ table, outKeys, outTerms.symm ▸ hphys.terms, ?_, ?_, ?_,
      hstage.phys.quotValid, unpacked, outTerms.symm ▸ hphys.freshBase, ?_, ?_, ?_,
      outTerms.symm ▸ hphys.hintBasesUnpacked⟩
    · rw [outTerms, outEnv, names]
      exact hphys.termNames
    · rw [outEnv, names]
      exact fun n d read => DeclNamesIn.grow_bound namesLe (hstage.phys.envNames n d read)
    · rw [outTerms]
      exact fun n d read => DeclHandlesIn.grow_bounds termsLe levelsLe (hstage.phys.envHandles n d read)
    · rw [outEnv, compact]
      exact hphys.compactNone
    · unfold Unleased
      rw [outTerms, outEnv, names, keys, namesLedger]
      obtain ⟨packed, extra, args, mask, nats, strs, free, heads, prev, levels, fam⟩ := hphys.termsUnleased
      exact ⟨noHolders, hphys.namesUnleased.1, hphys.namesUnleased.2.1, hphys.namesUnleased.2.2,
        packed, extra, args, mask, nats, strs, free, heads, prev, levels, fam,
        noSaves.trans hstage.phys.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [outShape]
      exact hphys.depsTail
  rw [entryShape] at outer
  obtain ⟨transaction, dependencies, undo, views, nameIndex, levelIndex, exprIndex, base, _,
    recording, root, threads, midWritten, _, _, _⟩ := outer
  have outViews : out.views = s.views := by rw [outShape]; exact views
  have outBase : out.base_verdicts = s.base_verdicts := by rw [outShape]; exact base
  have outJournal : EnvJournaled out.env (g.marks.reverse.map (·.e0)) := outEnv.symm ▸ journal
  have nameChain := pairwise_snoc_extend hstage.marks.nameChain extend.2.1
  have old := hstage.marks.chain
  rw [List.pairwise_append] at old
  have chain : (g.marks.reverse.map (·.inpC.t) ++ [out.t]).Pairwise TermsPrefix := by
    rw [List.pairwise_append]
    refine ⟨old.1, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    exact (old.2.2 x hx s.t (List.mem_singleton_self _)).trans extend.1
  have marks : RepMarks out k { g with rows := rowsAfter g.rows ds } ctr := by
    refine ⟨hstage.marks.mark, ?_, ?_, ?_, hstage.marks.parents, hstage.marks.owners, outJournal,
      chain, nameChain, ?_, ?_, hstage.marks.depUndoDesc, hstage.marks.outermostUndo, ?_, hstage.marks.model⟩
    · exact hstage.marks.views.congr outViews (by rw [outShape]; exact root)
    · rw [outShape]
      exact ⟨nameIndex.symm ▸ hstage.marks.readers.1, levelIndex.symm ▸ hstage.marks.readers.2.1,
        exprIndex.symm ▸ hstage.marks.readers.2.2⟩
    · rw [outShape]
      exact transaction.trans hstage.marks.transaction
    · intro mark mem
      have atMark := hstage.marks.depUndo mark mem
      have depEq : out.dependencies = s.dependencies := by rw [outShape]; exact dependencies
      have undoEq : out.dependency_undo = s.dependency_undo := by rw [outShape]; exact undo
      unfold DepUndoAt at *
      rw [depEq, undoEq]
      exact atMark
    · rw [outShape]
      exact undo.symm ▸ hstage.marks.outermost
    · intro mark mem
      obtain ⟨savedBase, savedRoot, savedThreads⟩ := hstage.marks.constant mark mem
      exact ⟨savedBase.trans outBase.symm, by rw [outShape]; exact savedRoot.trans root.symm,
        by rw [outShape]; exact savedThreads.trans threads.symm⟩
  have keepRows : RowsKept s.env out.env := by
    intro n d hit
    exact ⟨d, ((physical.envRows.map n).trans (hstage.phys.envRows.map n).symm).trans hit, .refl _⟩
  have caches : RepCachesFailed out := by
    refine ⟨?_, ?_, ?_⟩
    · rw [outBase]
      exact hstage.caches.baseHolder.grow extend.2.2.1 extend.2.2.2.1
        (IndexExtends.of_extends extend.2.2.2.2.2) (IndexExtends.of_extends extend.2.2.2.2.1) keepRows
    · rw [outShape]
      exact recording.trans hstage.caches.constant.1
    · rw [outEnv, written]
      exact midWritten.trans (entryWritten.trans hstage.caches.constant.2)
  have cache := refresh_context_cached_of_wf
    (inp := { mid with env := restored, transaction_failed := s.transaction_failed })
    ctx.1 ctx.2.1 ctx.2.2 hrefresh
  refine ⟨extend, ⟨by rw [outShape]; exact hstage.unpoisoned, hstage.arenas.trans extend,
    physical, ?_, marks, caches, cache, ?_⟩⟩
  · intro row member
    obtain ⟨n, raw, present, denotes⟩ := hstage.rowsForward row member
    exact ⟨n, raw, present, denotes.mono extend⟩
  · rwa [outTerms, outEnv, names]

private theorem FreshOfAccepted.extend {s s' : parse.Input} {k : Model.K} {n : U32}
    (h : FreshOfAccepted k s n) (keys : NameKeysOK s.env)
    (bound : n.val < arenaLen s.env.names) (grow : ArenasExtend s s') :
    FreshOfAccepted k s' n := by
  intro row member denotes
  obtain ⟨beforeName, before⟩ := denotesName_total_of_wf keys (by rwa [← keys.tables.2.2.1])
  have same := DenotesName.functional (before.mono grow) denotes
  exact h row member (same ▸ before)

private theorem recursor_declarations_names {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {isK : Bool} {elim : U32}
    {recs : alloc.vec.Vec env.Decl}
    (h : inductive.recursor_declarations ck inds ctors shapes recnames recps levels isK elim =
      .ok (.Ok recs, ck')) :
    ∀ d ∈ recs.val, d.name ∈ recnames.val := by
  have work (self : inductive.Recursors) (infos : Slice inductive.Info) (args) (b : Bool) :
      ∀ it ck generated idx out,
        inductive.Recursors.declarations_loop self inds infos ctors args it b ck generated idx = .ok out →
        (∀ d ∈ generated.val, d.name ∈ self.names.val) → ∀ d ∈ out.1.val, d.name ∈ self.names.val := by
    partial_induct inductive.Recursors.declarations_loop
    intro loop ih it ck generated idx out run known
    obtain ⟨⟨entry, it'⟩, _, run⟩ := bind_eq_ok run
    cases entry with
    | none =>
      cases Result.ok_injective run
      exact known
    | some entry =>
      obtain ⟨i, ind⟩ := entry
      iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
      iterate 4 obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨key, read, run⟩ := bind_eq_ok run
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨next, push, run⟩ := bind_eq_ok run
      apply ih _ _ _ _ _ run
      intro d hd
      rw [vec_push_val_phys push, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact known d hd
      · exact List.mem_of_getElem? (slice_index_usize_val read)
  unfold inductive.recursor_declarations at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨loc, _⟩, _, h⟩ := bind_eq_ok h
  cases loc with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨⟨motive, _⟩, _, h⟩ := bind_eq_ok h
    cases motive with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨minor, _⟩, _, h⟩ := bind_eq_ok h
      cases minor with
      | Err _ => cases Result.ok_injective h
      | Ok minor =>
        obtain ⟨_, _⟩ := minor
        obtain ⟨⟨_, _⟩, declarations, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold inductive.Recursors.declarations at declarations
        iterate 2 obtain ⟨_, _, declarations⟩ := bind_eq_ok declarations
        exact work _ _ _ _ _ _ _ _ _ declarations (by simp [alloc.vec.Vec.new])

private theorem restore_map_find_none (keyName : U32) :
    ∀ (it it' : core.slice.iter.Iter (U32 × U32)),
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
        inductive.Nested.restore_recursor.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32U32Bool
        it keyName = .ok (none, it') →
      ∀ p ∈ sliceRest it, p.1 ≠ keyName := by
  intro it it' run
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find at run
  revert run
  revert it it'
  partial_induct StdModel.find
  intro loop ih it it' run
  dsimp only at run
  obtain ⟨⟨next, step⟩, pop, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases xs : sliceRest it with
  | nil => simp
  | cons p rest =>
    rw [xs] at head tail
    cases head
    obtain ⟨⟨check, key⟩, returned, run⟩ := bind_eq_ok run
    unfold inductive.Nested.restore_recursor.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32U32Bool.call_mut at returned
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    by_cases equal : p.1 = keyName
    · simp [equal] at run
    · simp [equal] at run
      intro p' hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact equal
      · exact ih _ _ run _ (tail.symm ▸ hp)

private theorem restore_rule_loop_refused (recmap : Slice (U32 × U32)) (self : inductive.Nested) :
    ∀ iter inp acc out, inductive.Nested.restore_recursor_loop recmap iter self inp acc = .ok out →
      ∀ p, out = .inr p → ∃ e, p.1 = .Err e := by
  partial_induct inductive.Nested.restore_recursor_loop
  intro loop ih it inp acc out h p refused
  subst out
  obtain ⟨⟨entry, it'⟩, _, h⟩ := bind_eq_ok h
  cases entry with
  | none => cases Result.ok_injective h
  | some r =>
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨answer, _⟩, _, h⟩ := bind_eq_ok h
    cases answer with
    | Err e => cases Result.ok_injective h; exact ⟨e, rfl⟩
    | Ok v =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact ih _ _ _ _ h _ rfl

private theorem restore_recursor_name {s s' : parse.Input} {nst : inductive.Nested} {d d' : env.Decl}
    {mapping : Slice (U32 × U32)} {recnames : List U32}
    (hcall : inductive.Nested.restore_recursor nst s d mapping = .ok (.Ok d', s'))
    (nameIn : d.name ∈ recnames ++ mapping.val.map Prod.fst) :
    d'.name ∈ recnames ++ mapping.val.map Prod.snd ∧ ∀ str, d'.kind ≠ .Quot str := by
  unfold inductive.Nested.restore_recursor at hcall
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨o, it⟩, hfind, hcall⟩ := bind_eq_ok hcall
  obtain ⟨nm, hname, hcall⟩ := bind_eq_ok hcall
  have outName : nm ∈ recnames ++ mapping.val.map Prod.snd := by
    cases o with
    | none =>
      have hn := restore_map_find_none _ _ _ hfind
      unfold core.slice.Slice.iter at hi
      cases Result.ok_injective hi
      have hd : nm = d.name := (Result.ok_injective hname).symm
      rw [hd]
      rcases List.mem_append.mp nameIn with primary | privateName
      · exact List.mem_append_left _ primary
      · obtain ⟨p, hp, eq⟩ := List.mem_map.mp privateName
        exact (hn p (by simpa [sliceRest] using hp) eq).elim
    | some p =>
      have hp := slice_find_mem hfind
      unfold core.slice.Slice.iter at hi
      cases Result.ok_injective hi
      obtain ⟨old, new⟩ := p
      have hn : nm = new := (Result.ok_injective hname).symm
      rw [hn]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(old, new), by simpa [sliceRest] using hp, rfl⟩)
  obtain ⟨⟨r, _⟩, _, hcall⟩ := bind_eq_ok hcall
  cases r with
  | Err e => cases Result.ok_injective hcall
  | Ok v =>
    cases hk : d.kind with
    | Recursor params indices motives minors rules k ind =>
      rw [hk] at hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨step, loop, hcall⟩ := bind_eq_ok hcall
      cases step with
      | inr out =>
        obtain ⟨r, _⟩ := out
        obtain ⟨_, refused⟩ := restore_rule_loop_refused _ _ _ _ _ _ loop _ rfl
        cases Result.ok_injective hcall
        cases refused
      | inl out =>
        obtain ⟨_, _, _⟩ := out
        iterate 3 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        cases Result.ok_injective hcall
        exact ⟨outName, fun _ impossible => by cases impossible⟩
    | _ => all_goals rw [hk] at hcall; simp at hcall

private theorem restore_recursors_names {s s' : parse.Input} {nst : inductive.Nested}
    {raw rest : alloc.vec.Vec env.Decl} {mapping : Slice (U32 × U32)} {recnames : List U32}
    (hcall : inductive.Nested.restore_recursors nst s raw mapping = .ok (.Ok rest, s'))
    (names : ∀ d ∈ raw.val, d.name ∈ recnames ++ mapping.val.map Prod.fst) :
    ∀ d ∈ rest.val, d.name ∈ recnames ++ mapping.val.map Prod.snd ∧ ∀ str, d.kind ≠ .Quot str := by
  have work : ∀ it inp acc out,
      inductive.Nested.restore_recursors_loop mapping it nst inp acc = .ok out →
      (∀ d ∈ it.val, d.name ∈ recnames ++ mapping.val.map Prod.fst) →
      (∀ d ∈ acc.val, d.name ∈ recnames ++ mapping.val.map Prod.snd ∧ ∀ str, d.kind ≠ .Quot str) →
      ∀ rest, out.1 = .Ok rest →
        ∀ d ∈ rest.val, d.name ∈ recnames ++ mapping.val.map Prod.snd ∧ ∀ str, d.kind ≠ .Quot str := by
    partial_induct inductive.Nested.restore_recursors_loop
    intro loop ih it inp acc out run names filled rest success
    obtain ⟨⟨item, it'⟩, next, run⟩ := bind_eq_ok run
    rcases intoIter_next_cases next with ⟨rfl, _⟩ | ⟨d, rfl, listEq⟩
    · cases Result.ok_injective run
      cases core.result.Result.Ok.inj success
      exact filled
    · obtain ⟨⟨answer, _⟩, restore, run⟩ := bind_eq_ok run
      cases answer with
      | Err _ => cases Result.ok_injective run; cases success
      | Ok row =>
        have moved := restore_recursor_name restore (names d (by rw [listEq]; exact List.mem_cons_self))
        obtain ⟨added, push, run⟩ := bind_eq_ok run
        apply ih _ _ _ _ run _ _ rest success
        · intro d hd
          exact names d (by rw [listEq]; exact List.mem_cons_of_mem _ hd)
        · intro d hd
          rw [vec_push_val_phys push, List.mem_append, List.mem_singleton] at hd
          rcases hd with hd | rfl
          · exact filled d hd
          · exact moved
  unfold inductive.Nested.restore_recursors at hcall
  obtain ⟨iter, hiter, hcall⟩ := bind_eq_ok hcall
  unfold alloc.vec.IntoIteratorVec.into_iter at hiter
  cases Result.ok_injective hiter
  exact work _ _ _ _ hcall names (by simp [alloc.vec.Vec.new]) _ rfl
private theorem generation_checker_continuing_verdicts {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {store : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)}
    {ck : check.Checker} (base : nbe.Known × NativeVerdicts)
    (h : check.Checker.continuing t ev ctx store params unsafe_ locals binders = .ok ck) :
    VerdictsFrom ck.en.s store base := by
  unfold check.Checker.continuing at h
  obtain ⟨engine, create, h⟩ := bind_eq_ok h
  obtain ⟨next, initLocals, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.initialize_locals at initLocals
  iterate 2 obtain ⟨_, _, initLocals⟩ := bind_eq_ok initLocals
  cases Result.ok_injective initLocals
  have frame := generation_engine_new_verdicts base create
  exact frame

private abbrev StageContextFrame (s out : parse.Input) : Prop :=
  ContextProgress out s ∧ out.base_verdicts = s.base_verdicts

private theorem StageContextFrame.trans {a b c : parse.Input}
    (h₁ : StageContextFrame a b) (h₂ : StageContextFrame b c) : StageContextFrame a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

private theorem stage_context_fixed {a b : parse.Input}
    (hc : b.context = a.context) (hg : b.generations = a.generations)
    (hb : b.base_verdicts = a.base_verdicts) : StageContextFrame a b :=
  ⟨ContextProgress.of_eq hc hg, hb⟩

private theorem stage_context_insert {inp out : parse.Input} {d : env.Decl}
    (h : parse.Input.insert_decl inp d = .ok (.Ok (), out)) : StageContextFrame inp out := by
  obtain ⟨record, progress⟩ := insert_decl_frame h
  exact ⟨progress, by rw [record]⟩

private theorem declare_formers_context_loop (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (rec : Bool) (res : U32) :
    ∀ iter inp out, inductive.declare_checked_inductives_loop inds ctors names iter inp rec res =
      .ok out →
    match out with
    | .inl out => StageContextFrame inp out
    | .inr out => out.1 ≠ .Ok () := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact stage_context_fixed rfl rfl rfl
  | some member =>
    obtain ⟨i, index⟩ := member
    iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨branch, hbranch, run⟩ := bind_eq_ok run
    split at hbranch
    · obtain ⟨_, _, hbranch⟩ := bind_eq_ok hbranch
      cases Result.ok_injective hbranch
      cases Result.ok_injective run
      intro impossible
      cases impossible
    · iterate 7 obtain ⟨_, _, hbranch⟩ := bind_eq_ok hbranch
      obtain ⟨⟨verdict, nxt⟩, inserted, hbranch⟩ := bind_eq_ok hbranch
      cases verdict with
      | Err e =>
        cases Result.ok_injective hbranch
        cases Result.ok_injective run
        intro impossible
        cases impossible
      | Ok u =>
        cases u
        cases Result.ok_injective hbranch
        have rest := ih _ _ _ run
        cases out with
        | inl out => exact (stage_context_insert inserted).trans rest
        | inr out => exact rest

private theorem declare_formers_context {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names idx : Slice U32} {rec : Bool} {res : U32}
    (h : inductive.declare_checked_inductives inp inds ctors names rec res idx = .ok (.Ok (), out)) :
    StageContextFrame inp out := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨opt, _, h⟩ := bind_eq_ok h
  cases opt with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some lv =>
    iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨branch, step, h⟩ := bind_eq_ok h
    cases branch with
    | inl out' =>
      cases Result.ok_injective h
      exact declare_formers_context_loop _ _ _ _ _ _ _ _ step
    | inr out' =>
      have incompatible := declare_formers_context_loop _ _ _ _ _ _ _ _ step
      exact (incompatible (congrArg Prod.fst (Result.ok_injective h))).elim

private theorem declare_ctors_context_loop (np : Usize) :
    ∀ iter inp out, inductive.declare_constructors_loop iter inp np = .ok (.Ok (), out) →
      StageContextFrame inp out := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp out run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact stage_context_fixed rfl rfl rfl
  | some c =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨verdict, next⟩, inserted, run⟩ := bind_eq_ok run
    cases verdict with
    | Err e => cases Result.ok_injective run
    | Ok u =>
      cases u
      exact (stage_context_insert inserted).trans (ih _ _ _ run)

private theorem declare_ctors_context {inp out : parse.Input} {ctors : Slice inductive.Ctor}
    {np : Usize} (h : inductive.declare_constructors inp ctors np = .ok (.Ok (), out)) :
    StageContextFrame inp out := by
  unfold inductive.declare_constructors at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact declare_ctors_context_loop _ _ _ _ h

private theorem declare_rows_context_loop :
    ∀ iter inp out, inductive.declare_loop iter inp = .ok (.Ok (), out) → StageContextFrame inp out := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp out run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact stage_context_fixed rfl rfl rfl
  | some d =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨verdict, next⟩, inserted, run⟩ := bind_eq_ok run
    cases verdict with
    | Err e => cases Result.ok_injective run
    | Ok u =>
      cases u
      exact (stage_context_insert inserted).trans (ih _ _ _ run)

private theorem declare_rows_context {inp out : parse.Input} {rows : Slice env.Decl}
    (h : inductive.declare inp rows = .ok (.Ok (), out)) : StageContextFrame inp out := by
  unfold inductive.declare at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact declare_rows_context_loop _ _ _ h

private theorem check_rule_context {inp out : parse.Input} {checks checks' : nbe.Store}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_recursor_rules inp checks d = .ok (r, out, checks')) :
    StageContextFrame inp out := by
  unfold inductive.check_recursor_rules at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact stage_context_fixed rfl rfl rfl

private theorem check_rules_context_loop :
    ∀ iter inp checks out checks', inductive.check_computation_rules_loop iter inp checks =
      .ok (.Ok (), out, checks') → StageContextFrame inp out := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih iter inp checks out checks' run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact stage_context_fixed rfl rfl rfl
  | some d =>
    obtain ⟨⟨verdict, next, nextChecks⟩, hcheck, run⟩ := bind_eq_ok run
    cases verdict with
    | Err e => cases Result.ok_injective run
    | Ok u =>
      exact (check_rule_context hcheck).trans (ih _ _ _ _ _ run)

private theorem check_rules_context {inp out : parse.Input} {checks checks' : nbe.Store}
    {rows : Slice env.Decl}
    (h : inductive.check_computation_rules inp checks rows = .ok (.Ok (), out, checks')) :
    StageContextFrame inp out := by
  unfold inductive.check_computation_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact check_rules_context_loop _ _ _ _ _ h

private theorem replace_row_context {inp out : parse.Input} {row : env.Decl}
    (h : inductive.replace inp row = .ok out) : StageContextFrame inp out := by
  unfold inductive.replace at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact stage_context_fixed rfl rfl rfl

private theorem install_rules_context_loop :
    ∀ iter inp out, inductive.install_rules_loop iter inp = .ok out → StageContextFrame inp out := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out run
  obtain ⟨⟨o, iter'⟩, _, run⟩ := bind_eq_ok run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact stage_context_fixed rfl rfl rfl
  | some d =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, replace, run⟩ := bind_eq_ok run
    exact (replace_row_context replace).trans (ih _ _ _ run)

private theorem install_rules_context {inp out : parse.Input} {checks checks' : nbe.Store}
    {rows : Slice env.Decl} (h : inductive.install_rules inp checks rows = .ok (out, checks')) :
    StageContextFrame inp out := by
  unfold inductive.install_rules at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, install, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact install_rules_context_loop _ _ _ install

private theorem generate_inner_context {inp out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {rows : alloc.vec.Vec env.Decl} {rec refl : Bool} {res : U32} {idx : alloc.vec.Vec U32}
    (h : inductive.generate_inner inp checks inds ctors names =
      .ok (.Ok (rows, rec, refl, res, idx), out, checks')) :
    StageContextFrame inp out := by
  obtain ⟨t, i, ps, levels, formerParams, local1, binders1, local2, binders2, formerNames,
    shapes, onlyProp, k, recPs, elim, p1, ck1, end1, t2, checks1, before2, p2,
    ck2, end2, t4, checks2, before3, p3, ck3, end3, t6, checks3, t7, e7, p4,
    ck4, end4, t9, checks4, depCtx, known, without, declared, checked, ruleChecks,
    _, _, _, _, _, _, _, _, _, _, _, _, placedFormers, _, _, _, placedCtors, _, _, _,
    _, _, _, _, _, _, _, _, _, placedRows, checkedRows, installed⟩ := generate_inner_calls h
  have beforeFormers : StageContextFrame inp { inp with t := t2 } := stage_context_fixed rfl rfl rfl
  have afterFormers := beforeFormers.trans (declare_formers_context placedFormers)
  have beforeCtors : StageContextFrame before2 { before2 with t := t4 } := stage_context_fixed rfl rfl rfl
  have afterCtors := (afterFormers.trans beforeCtors).trans (declare_ctors_context placedCtors)
  have beforeRows : StageContextFrame before3 { before3 with t := t9, env := e7 } :=
    stage_context_fixed rfl rfl rfl
  exact ((((afterCtors.trans beforeRows).trans (declare_rows_context placedRows)).trans
    (check_rules_context checkedRows)).trans (install_rules_context installed))


private theorem computation_rules_verdicts_from {inp out : parse.Input}
    {checks checks' : nbe.Store} {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : inductive.check_computation_rules inp checks recs = .ok (r, out, checks')) :
    VerdictsFrom checks' checks inp.base_verdicts := by
  have work : ∀ iter inp checks out, inductive.check_computation_rules_loop iter inp checks = .ok out →
      VerdictsFrom out.2.2 checks inp.base_verdicts := by
    partial_induct inductive.check_computation_rules_loop
    intro loop ih iter inp checks out run
    obtain ⟨⟨o, it'⟩, _, run⟩ := bind_eq_ok run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact VerdictsFrom.refl _ _
    | some row =>
      obtain ⟨⟨r, checkedAt, st⟩, checked, run⟩ := bind_eq_ok run
      have step := rule_checker_verdicts_from checked
      have base : checkedAt.base_verdicts = inp.base_verdicts := by rw [check_recursor_rules_frame checked]
      cases r with
      | Err e =>
        cases Result.ok_injective run
        exact step
      | Ok _ =>
        have later := ih _ _ _ _ run
        rw [base] at later
        exact later.trans step
  unfold inductive.check_computation_rules at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  exact work _ _ _ _ run

/-- Positive verdicts returned by a successful block generation come from its entry checker
store or the base verdicts under the same key. -/
theorem generate_inner_verdicts_from_phys {inp out : parse.Input} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {recs : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {res : U32}
    {idx : alloc.vec.Vec U32}
    (hcall : inductive.generate_inner inp checks inds ctors recnames =
      .ok (.Ok (recs, recursive, reflexive, res, idx), out, checks')) :
    VerdictsFrom checks' checks inp.base_verdicts := by
  obtain ⟨t, i, ps, levels, formerParams, local1, binders1, local2, binders2, formerNames,
    shapes, onlyProp, k, recPs, elim, p1, ck1, end1, t2, checks1, before2, p2,
    ck2, end2, t4, checks2, before3, p3, ck3, end3, t6, checks3, t7, e7, p4,
    ck4, end4, t9, checks4, depCtx, known, without, declared, checked, ruleChecks,
    _, _, _, _, _, _, _, _, start1, body1, parts1, _, placeFormers, start2, body2, parts2,
    placeCtors, start3, body3, _, parts3, _, start4, body4, parts4, _, _, _, _, placeRecs,
    checkRules, installed⟩ := generate_inner_calls hcall
  have base2 : before2.base_verdicts = inp.base_verdicts := (declare_formers_context placeFormers).2
  have base3 : before3.base_verdicts = inp.base_verdicts := (declare_ctors_context placeCtors).2.trans base2
  have base4 : declared.base_verdicts = inp.base_verdicts := (declare_rows_context placeRecs).2.trans base3
  have from1 := generation_checker_with_safety_verdicts inp.base_verdicts start1
  have from2 := generation_checker_continuing_verdicts inp.base_verdicts start2
  have from3 := generation_checker_continuing_verdicts inp.base_verdicts start3
  have from4 := generation_checker_with_safety_verdicts inp.base_verdicts start4
  obtain ⟨native1, key1⟩ := check_formers_and_domains_verdict_fields body1
  obtain ⟨native2, key2⟩ := check_ctors_verdict_fields body2
  obtain ⟨native3, key3⟩ := eliminates_only_into_prop_verdict_fields body3
  obtain ⟨native4, key4⟩ := recursor_declarations_verdict_fields body4
  have readParts {ck : check.Checker} {t : term.Terms} {s : nbe.Store} :
      check.Checker.into_parts ck = .ok (t, s) → s = ck.en.s := by
    intro h
    exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  have stage1 := stage_store_from p1.selectStore
  have stage2 := stage_store_from p2.selectStore
  have stage3 := stage_store_from p3.selectStore
  have stage4 : VerdictsFrom p4.selected checks3 inp.base_verdicts :=
    base3 ▸ (stage_store_from p4.selectStore).2
  change _ ∧ VerdictsFrom _ _ inp.base_verdicts at stage1
  rw [base2] at stage2
  rw [base3] at stage3
  have h1 : VerdictsFrom checks1 checks inp.base_verdicts :=
    (readParts parts1).symm ▸ (VerdictsFrom.of_eq _ native1 key1).trans (from1.trans stage1.2)
  have h2 : VerdictsFrom checks2 checks inp.base_verdicts :=
    (readParts parts2).symm ▸ (VerdictsFrom.of_eq _ native2 key2).trans (from2.trans (stage2.2.trans h1))
  have h3 : VerdictsFrom checks3 checks inp.base_verdicts :=
    (readParts parts3).symm ▸ (VerdictsFrom.of_eq _ native3 key3).trans (from3.trans (stage3.2.trans h2))
  have h4 : VerdictsFrom checks4 checks inp.base_verdicts :=
    (readParts parts4).symm ▸ (VerdictsFrom.of_eq _ native4 key4).trans (from4.trans (stage4.trans h3))
  have rule := computation_rules_verdicts_from checkRules
  rw [base4] at rule
  unfold inductive.install_rules at installed
  iterate 2 obtain ⟨_, _, installed⟩ := bind_eq_ok installed
  obtain ⟨_, reset, installed⟩ := bind_eq_ok installed
  cases Result.ok_injective installed
  obtain ⟨⟨_, _, resetFields⟩, _⟩ := reset_keeping_verdicts_spec reset
  exact (VerdictsFrom.of_eq _
    (congrArg nbe.Store.native resetFields) (congrArg nbe.Store.verdict_known resetFields)).trans
      (rule.trans h4)


private theorem generate_auxiliary_success_effects {s₀ s entry mid : parse.Input}
    {saved : env.SavedDecls} {checks checks' : nbe.Store} {g : RepGhost} {ctr : Nat}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {aux : Slice U32} {recmap : Slice (U32 × U32)} {recnames : List U32}
    {recursive reflexive : Bool} {res : U32}
    {idx : alloc.vec.Vec U32} {rest : alloc.vec.Vec env.Decl} {rows : U32 → Option env.Decl}
    (hact : SavedDeclsActive s saved entry)
    (hcore : IndFailCoreDuringSave s₀ s saved ⟨[], [], false⟩ g ctr entry entry)
    (hctx : ContextWellFormed entry) (hstore : StorePhysOK checks entry.t.scope entry.env.names)
    (phys : RepPhysFailedDuringSave s saved entry rows) (hnst : NestedWF nst entry)
    (haux : ∀ n ∈ aux.val, n.val < arenaLen entry.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen entry.env.names ∧ p.2.val < arenaLen entry.env.names)
    (hauxNames : aux.val = recnames ++ recmap.val.map Prod.fst)
    (run : inductive.generate_auxiliary entry checks nst inds ctors aux recmap =
      .ok (.Ok (recursive, reflexive, res, idx, rest), mid, checks')) :
    ContextProgress mid entry ∧ VerdictsFrom checks' checks entry.base_verdicts ∧
    ∀ d ∈ rest.val, d.name ∈ recnames ++ recmap.val.map Prod.snd ∧ ∀ str, d.kind ≠ .Quot str := by
  unfold inductive.generate_auxiliary at run
  obtain ⟨⟨generated, beforeLevels, genChecks⟩, hgen, run⟩ := bind_eq_ok run
  obtain ⟨mapped, hmap, run⟩ := bind_eq_ok run
  unfold core.result.Result.map_err at hmap
  cases generated with
  | Err err =>
    obtain ⟨_, _, hmap⟩ := bind_eq_ok hmap
    cases Result.ok_injective hmap
    cases Result.ok_injective run
  | Ok val =>
    cases Result.ok_injective hmap
    obtain ⟨recs, rec, refl, result, fullIdx⟩ := val
    have wellformed : BlockInputsWF entry (alloc.vec.Vec.deref nst.inds).val
        (alloc.vec.Vec.deref nst.ctors).val := by
      simpa only [vec_deref_val] using
        (show BlockInputsWF entry nst.inds.val nst.ctors.val from
          ⟨fun i hi => ⟨hnst.terms.inds i hi, hnst.inds i hi⟩,
           fun c hc => ⟨hnst.terms.ctors c hc, hnst.ctors c hc⟩⟩)
    have fresh {nm : U32} : FreshOfAccepted ⟨[], [], false⟩ entry nm := by
      intro r hr
      simp [Model.allRows] at hr
    obtain ⟨levelCore, _, _, success⟩ := inductive_generate_during_save_phys_frame
      hact hcore hctx hstore wellformed haux ⟨fun _ _ => fresh, fun _ _ => fresh, fun _ _ => fresh⟩ hgen
    obtain ⟨recsIn, resIn, idxIn⟩ := success _ _ _ _ _ rfl
    have grow := levelCore.2.1
    obtain ⟨_, levelPhys, _, _, _⟩ := levelCore.2.2.2
    have termLe := arenaLen_le_of_extends phys.terms.store.terms.store.packed
      levelPhys.terms.store.terms.store.packed grow.2.2.1.packed
    have levelLe := arenaLen_le_of_extends phys.terms.levels.mem levelPhys.terms.levels.mem grow.2.2.2.1
    have nameLe := arenaLen_le_of_extends phys.keys.tables.1 levelPhys.keys.tables.1 grow.2.2.2.2.1
    have nestedLevels := hnst.grow_bounds termLe levelLe nameLe
    obtain ⟨⟨container, checked⟩, hlevels, run⟩ := bind_eq_ok run
    obtain ⟨shape, hx, checkPhys⟩ := nested_check_container_levels_sim
      levelPhys.termsOnly levelPhys.envRows levelPhys.envHandles levelPhys.envNames nestedLevels resIn
      (by simpa only [vec_deref_val] using idxIn) hlevels
    cases container with
    | Err e => cases Result.ok_injective run
    | Ok value =>
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨restored, final⟩, restoration, run⟩ := bind_eq_ok run
      have termLe' := arenaLen_le_of_extends levelPhys.terms.store.terms.store.packed
        checkPhys.terms.store.terms.store.packed hx.2.2.1.packed
      have levelLe' := arenaLen_le_of_extends levelPhys.terms.levels.mem checkPhys.terms.levels.mem hx.2.2.2.1
      have nameLe' : arenaLen beforeLevels.env.names ≤ arenaLen checked.env.names := by rw [shape]
      have nestedChecked := nestedLevels.grow_bounds termLe' levelLe' nameLe'
      have recmapIn : ∀ p ∈ recmap.val,
          p.1.val < arenaLen checked.env.names ∧ p.2.val < arenaLen checked.env.names :=
        fun p hp => ⟨(hrm p hp).1.trans_le (nameLe.trans nameLe'), (hrm p hp).2.trans_le (nameLe.trans nameLe')⟩
      have recsChecked : ∀ row ∈ recs.val,
          DeclHandlesIn checked.t row ∧ DeclNamesIn (arenaLen checked.env.names) row :=
        fun row hp => ⟨DeclHandlesIn.grow_bounds termLe' levelLe' (recsIn row hp).2,
          DeclNamesIn.grow_bound nameLe' (recsIn row hp).1⟩
      obtain ⟨finalFields, _, _, _⟩ :=
        nested_restore_recursors_sim checkPhys nestedChecked recmapIn recsChecked restoration
      obtain ⟨answer, mapped, run⟩ := bind_eq_ok run
      unfold core.result.Result.map_err at mapped
      cases restored with
      | Err e =>
        obtain ⟨_, _, mapped⟩ := bind_eq_ok mapped
        cases Result.ok_injective mapped
        cases Result.ok_injective run
      | Ok ds =>
        cases Result.ok_injective mapped
        cases Result.ok_injective run
        unfold inductive.generate at hgen
        obtain ⟨⟨generated, _, _⟩, inner, hgen⟩ := bind_eq_ok hgen
        obtain ⟨_, mapped, hgen⟩ := bind_eq_ok hgen
        unfold core.result.Result.map_err at mapped
        cases generated with
        | Err e =>
          obtain ⟨_, _, mapped⟩ := bind_eq_ok mapped
          cases Result.ok_injective mapped
          cases Result.ok_injective hgen
        | Ok val =>
          cases Result.ok_injective mapped
          cases Result.ok_injective hgen
          refine ⟨?_, generate_inner_verdicts_from_phys inner, ?_⟩
          · have hp := (generate_inner_context inner).1
            have pass : ContextProgress checked beforeLevels := by rw [shape]; exact ContextProgress.refl _
            have final : ContextProgress mid checked := by rw [finalFields]; exact ContextProgress.refl _
            exact final.trans (pass.trans hp)
          · have calls := generate_inner_calls inner
            repeat' obtain ⟨_, calls⟩ := calls
            have names : ∀ row ∈ recs.val, row.name ∈ aux.val :=
              recursor_declarations_names (by assumption)
            apply restore_recursors_names restoration
            simpa only [hauxNames] using names

/-- m3-inductive §1.5 and §2.2 N3: a successful saved callback restores the entry rows,
advances the cached context, and leaves each positive verdict traceable to an entry verdict. -/
theorem with_saved_decls_gen_aux_reply_success_frame {s₀ s s' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl}
    {checks checks' : nbe.Store} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {reply : DeclMapReply} {recursive reflexive : Bool} {res : U32}
    {idx : alloc.vec.Vec U32} {rest : alloc.vec.Vec env.Decl}
    (hstage : BlockStagePhys s₀ k g ctr ds s checks)
    (hnst : NestedWF nst s) (hwf : BlockInputsWF s inds.val ctors.val)
    (haux : ∀ n ∈ aux.val, n.val < arenaLen s.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hauxNames : aux.val = recnames.val ++ recmap.val.map Prod.fst)
    (hfresh : ∀ n ∈ recnames.val ++ recmap.val.map Prod.snd, FreshOfAccepted k s n)
    (hreply : ArcReplyOK s.env.decls reply)
    (hcall : withSavedDeclsGenAuxReply reply s (checks, nst, inds, ctors, aux, recmap) =
      .ok (.Ok (recursive, reflexive, res, idx, rest), s', (checks', nst, inds, ctors, aux, recmap))) :
    ArenasExtend s s' ∧ BlockStagePhys s₀ k g ctr ds s' checks' ∧ NestedWF nst s' ∧
    ContextProgress s' s ∧ VerdictsFrom checks' checks s.base_verdicts ∧
    res.val < arenaLen s'.t.u.levels ∧
    (∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) ∧
    ∀ d ∈ rest.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d ∧
      FreshOfAccepted k s' d.name := by
  unfold withSavedDeclsGenAuxReply at hcall
  dsimp only at hcall
  obtain ⟨⟨saved, ev⟩, hsave, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨verdict, mid, middleStore⟩, auxiliary, hcall⟩ := bind_eq_ok hcall
  cases verdict with
  | Err err =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
  | Ok args =>
    obtain ⟨restored, hrestore, hcall⟩ := bind_eq_ok hcall
    obtain ⟨out, hrefresh, hcall⟩ := bind_eq_ok hcall
    obtain ⟨verdictEq, tailEq⟩ := Prod.mk.inj (Result.ok_injective hcall)
    have payloadEq := core.result.Result.Ok.inj verdictEq
    subst args
    obtain ⟨eqOut, capEq⟩ := Prod.mk.inj tailEq
    subst out
    have storeEq := congrArg Prod.fst capEq
    change middleStore = checks' at storeEq
    subst middleStore
    obtain ⟨act, entryPhys, entryJournal, entryCache, entryStore⟩ := hstage.open_save hreply hsave
    have savedShape := save_decls_reply_environment hreply hsave
    have names : ev.names = s.env.names := by rw [savedShape]
    have keys : ev.name_keys = s.env.name_keys := by rw [savedShape]
    let entry := { s with env := ev, transaction_failed := true }
    have entryGrow : ArenasExtend s entry := by
      dsimp only [entry, ArenasExtend, NamesPrefix]
      rw [names, keys]
      exact ArenasExtend.refl s
    have table (n : U32) : lookupDeclInMap ev.decls n = lookupDeclInMap s.env.decls n := by
      rw [entryPhys.envRows.map, hstage.phys.envRows.map]
    have kept : RowsKept s.env ev :=
      fun n d found => ⟨d, (table n).trans found, RowKept.refl d⟩
    have entryCaches : RepCachesFailed entry :=
      ⟨hstage.caches.baseHolder.grow entryGrow.2.2.1 entryGrow.2.2.2.1
        (by rw [keys]; exact .refl _) (by rw [names]; exact .refl _) kept,
        by dsimp only [entry]; rw [savedShape]; exact hstage.caches.constant⟩
    have emptyCore : IndFailCoreDuringSave s₀ s saved ⟨[], [], false⟩ g ctr entry entry :=
      ⟨hstage.arenas.trans entryGrow, ArenasExtend.refl _,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rowsAfter g.rows ds, entryPhys, by intro row member; simp [Model.allRows] at member,
        entryJournal, entryCaches⟩
    have hctx := ContextWellFormed.of_cached entryCache
    have nest : NestedWF nst entry := by
      exact ⟨hnst.terms, hnst.noLocalNames, by simpa only [entry, names] using hnst.ps,
        by simpa only [entry, names] using hnst.inds, by simpa only [entry, names] using hnst.indNames,
        by simpa only [entry, names] using hnst.ctors, by simpa only [entry, names] using hnst.mappingNames,
        by simpa only [entry, names] using hnst.ctorMapping, by simpa only [entry, names] using hnst.skipNames⟩
    have inBounds : BlockInputsWF entry inds.val ctors.val :=
      by simpa only [BlockInputsWF, entry, names] using hwf
    have auxBounds : ∀ n ∈ (alloc.vec.Vec.deref aux).val, n.val < arenaLen entry.env.names :=
      by simpa only [entry, vec_deref_val, names] using haux
    have mapBounds : ∀ p ∈ (alloc.vec.Vec.deref recmap).val,
        p.1.val < arenaLen entry.env.names ∧ p.2.val < arenaLen entry.env.names :=
      by simpa only [entry, vec_deref_val, names] using hrm
    have vacuous {n : U32} : FreshOfAccepted ⟨[], [], false⟩ entry n := by
      intro row member
      simp [Model.allRows] at member
    obtain ⟨midCore, midContext, midStore, bounds⟩ :=
      generate_auxiliary_sim act emptyCore hctx entryStore nest inBounds auxBounds mapBounds
        ⟨fun _ _ => vacuous, fun _ _ => vacuous, fun _ _ => vacuous⟩ auxiliary
    obtain ⟨beforeRefresh, verdicts, rows⟩ :=
      generate_auxiliary_success_effects act emptyCore hctx entryStore entryPhys nest auxBounds mapBounds
        (by simpa only [vec_deref_val] using hauxNames) auxiliary
    obtain ⟨_, midGrow, outer, _, midPhys, _, journal, _⟩ := midCore
    obtain ⟨grow, back⟩ := hstage.restore_saved act rfl (by dsimp only [entry]; rw [savedShape]) outer midPhys
      journal midGrow midContext midStore hrestore hrefresh
    obtain ⟨rRes, rIdx, rRows⟩ := bounds _ _ _ _ _ rfl
    have fields := (refresh_context_progress hrefresh).1
    have outTerms : s'.t = mid.t := by rw [fields]
    have outNames : s'.env.names = mid.env.names := by
      rw [fields]
      exact (restore_decls_environment midPhys.saveMode hrestore).1 ▸ rfl
    have refreshProgress : ContextProgress s' mid := (refresh_context_progress hrefresh).2.2
    have progress : ContextProgress s' s := refreshProgress.trans beforeRefresh
    have namesLe := arenaLen_le_of_extends hstage.phys.keys.tables.1 back.phys.keys.tables.1 grow.2.2.2.2.1
    have termsLe := arenaLen_le_of_extends hstage.phys.terms.store.terms.store.packed
      back.phys.terms.store.terms.store.packed grow.2.2.1.packed
    have levelsLe := arenaLen_le_of_extends hstage.phys.terms.levels.mem back.phys.terms.levels.mem grow.2.2.2.1
    refine ⟨grow, back, hnst.grow_bounds termsLe levelsLe namesLe, progress, verdicts,
      by rwa [outTerms], by rwa [outTerms], ?_⟩
    intro d member
    obtain ⟨termIn, nameIn⟩ := rRows d member
    have physicalNames : d.name ∈ recnames.val ++ recmap.val.map Prod.snd :=
      by simpa only [vec_deref_val] using (rows d member).1
    have oldBound : d.name.val < arenaLen s.env.names := by
      rcases List.mem_append.mp physicalNames with rec | target
      · have : d.name ∈ aux.val := by rw [hauxNames]; exact List.mem_append_left _ rec
        exact haux _ this
      · obtain ⟨p, hp, eq⟩ := List.mem_map.mp target
        rw [← eq]
        exact (hrm p hp).2
    exact ⟨outNames.symm ▸ nameIn, outTerms.symm ▸ termIn,
      (hfresh d.name physicalNames).extend hstage.phys.keys oldBound grow⟩


/-- m3-inductive §1.5, the refusal frame of the auxiliary callback on the route: an auxiliary refusal commits the inner
journal and restores the outer failure flag, on both save paths. A duplicate auxiliary former, constructor or private recursor makes
insert_arc refuse after a successful prefix of insertions. The callback replaces only the rows
that its own declare inserted with rules cleared. -/
theorem with_saved_decls_gen_aux_reply_refusal_frame {s₀ s s' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {reply : DeclMapReply} {err : error_ast.Error error.Diagnostic}
    {cap' : inductive.generate_nested.closure_1}
    (hstage : BlockStagePhys s₀ k g ctr ds s checks)
    (hnst : NestedWF nst s) (hwf : BlockInputsWF s inds.val ctors.val)
    (haux : ∀ n ∈ aux.val, n.val < arenaLen s.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hreply : ArcReplyOK s.env.decls reply)
    (hcall : withSavedDeclsGenAuxReply reply s (checks, nst, inds, ctors, aux, recmap) =
      .ok (.Err err, s', cap')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK cap'.1 s'.t.scope s'.env.names := by
  unfold withSavedDeclsGenAuxReply at hcall
  dsimp only at hcall
  obtain ⟨⟨saved, ev⟩, hsave, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨verdict, mid, outStore⟩, hauxRun, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases verdict with
  | Ok val =>
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | Err auxErr =>
    obtain ⟨ev', hdiscard, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨act, entryPhys, entryJournal, entryCache, entryStore⟩ := hstage.open_save hreply hsave
    have henv := save_decls_reply_environment hreply hsave
    have names : ev.names = s.env.names := by rw [henv]
    have keys : ev.name_keys = s.env.name_keys := by rw [henv]
    have nest : NestedWF nst { s with env := ev, transaction_failed := true } := by
      exact ⟨hnst.terms, hnst.noLocalNames, by simpa only [names] using hnst.ps,
        by simpa only [names] using hnst.inds, by simpa only [names] using hnst.indNames,
        by simpa only [names] using hnst.ctors, by simpa only [names] using hnst.mappingNames,
        by simpa only [names] using hnst.ctorMapping, by simpa only [names] using hnst.skipNames⟩
    have inBounds : BlockInputsWF { s with env := ev, transaction_failed := true } inds.val ctors.val :=
      by simpa only [BlockInputsWF, names] using hwf
    have auxBounds : ∀ n ∈ (alloc.vec.Vec.deref aux).val, n.val < arenaLen ev.names :=
      by simpa only [alloc.vec.Vec.deref, Slice.from_val, names] using haux
    have mapBounds : ∀ p ∈ (alloc.vec.Vec.deref recmap).val,
        p.1.val < arenaLen ev.names ∧ p.2.val < arenaLen ev.names :=
      by simpa only [alloc.vec.Vec.deref, Slice.from_val, names] using hrm
    let entry := { s with env := ev, transaction_failed := true }
    have entryGrowFromOuter : ArenasExtend s entry := by
      dsimp only [entry, ArenasExtend, NamesPrefix]
      rw [names, keys]
      exact ArenasExtend.refl s
    have lookup (n : U32) : lookupDeclInMap ev.decls n = lookupDeclInMap s.env.decls n := by
      rw [entryPhys.envRows.map, hstage.phys.envRows.map]
    have kept : RowsKept s.env ev :=
      fun n d found => ⟨d, (lookup n).trans found, RowKept.refl d⟩
    have entryCaches : RepCachesFailed entry :=
      ⟨hstage.caches.baseHolder.grow entryGrowFromOuter.2.2.1 entryGrowFromOuter.2.2.2.1
        (by rw [keys]; exact .refl _) (by rw [names]; exact .refl _) kept,
        by dsimp only [entry]; rw [henv]; exact hstage.caches.constant⟩
    have emptyCore : IndFailCoreDuringSave s₀ s saved ⟨[], [], false⟩ g ctr entry entry :=
      ⟨hstage.arenas.trans entryGrowFromOuter, ArenasExtend.refl _,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rowsAfter g.rows ds, entryPhys, by intro row member; simp [Model.allRows] at member,
        entryJournal, entryCaches⟩
    have fresh {n : U32} : FreshOfAccepted ⟨[], [], false⟩
        { s with env := ev, transaction_failed := true } n := by
      intro row member
      simp [Model.allRows] at member
    have context := ContextWellFormed.of_cached entryCache
    obtain ⟨physicalCore, _, store, _⟩ := generate_auxiliary_sim
      (s₂ := mid) (checks' := outStore) (inds := inds) (ctors := ctors)
      (auxrecnames := alloc.vec.Vec.deref aux) (recmap := alloc.vec.Vec.deref recmap)
      act emptyCore context entryStore nest inBounds auxBounds mapBounds
      ⟨fun _ _ => fresh, fun _ _ => fresh, fun _ _ => fresh⟩ hauxRun
    have keeps := generate_auxiliary_existing_lookup act emptyCore context entryStore
      entryPhys nest auxBounds mapBounds hauxRun
    obtain ⟨overallGrow, entryGrow, outer, rows, midPhys, _, journal, caches⟩ := physicalCore
    have core : IndFailCoreDuringSave s₀ s saved k g ctr { s with env := ev, transaction_failed := true } mid := by
      refine ⟨overallGrow, entryGrow, outer, rows, midPhys, ?_, journal, caches⟩
      intro row member
      obtain ⟨n, raw, present, denotes⟩ := hstage.rowsForward row member
      exact ⟨n, raw, Result.ok_injective ((midPhys.envRows.map n).symm.trans (keeps n raw present)),
        denotes.mono (entryGrowFromOuter.trans entryGrow)⟩
    have old := discard_decls_err hstage.phys.unleased.1 hstage.failCore act core hdiscard
    obtain ⟨outNames, outKeys⟩ := discard_decls_name_arenas hdiscard
    have grow : ArenasExtend s mid := by
      have fromEntry := core.2.1
      dsimp only [ArenasExtend, NamesPrefix] at fromEntry ⊢
      simpa only [names, keys] using fromEntry
    refine ⟨?_, old, ?_⟩
    · dsimp only [ArenasExtend, NamesPrefix] at grow ⊢
      simpa only [outNames, outKeys] using grow
    · simpa only [outNames] using store

end

/-- Verbatim body-level extraction of `inductive.generate_nested` (`Funs.lean:79961-80150`) with
only the single `with_saved_decls` call replaced by `withSavedDeclsGenAuxReply (reply input3.env)`,
so `generate_nested_eq_deviceReply` holds directly by unfolding and `with_saved_decls_gen_aux_eq_deviceReply`. -/
def generateNestedReply (reply : env.Environment → DeclMapReply) (input : parse.Input)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice Std.U32) (records : inductive.BlockRecords) :
    Result ((core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool ×
      Std.Usize × Std.U32 × (alloc.vec.Vec Std.U32)) (error_ast.Error
      error.Diagnostic)) × parse.Input × nbe.Store) := do
  let b ← inductive.may_have_nested input inds ctors records
  if b
  then
    let (r, input1, checks1) ← inductive.Nested.new input checks inds ctors
    match r with
    | core.result.Result.Ok val =>
      let (r1, val1, input2) ← inductive.Nested.replace_ctors val input1
      match r1 with
      | core.result.Result.Ok _ =>
        let r2 ← inductive.Nested.group_order val1 input2
        match r2 with
        | core.result.Result.Ok _ =>
          let nnested := alloc.vec.Vec.len val1.mapping
          let s : _root_.Sum _ ((core.result.Result ((alloc.vec.Vec env.Decl) ×
            Bool × Bool × Std.Usize × Std.U32 × (alloc.vec.Vec Std.U32))
            (error_ast.Error error.Diagnostic)) × _ × _) ←
            match records with
            | inductive.BlockRecords.Generated => Result.ok (Sum.inl checks1)
            | inductive.BlockRecords.Export _ =>
              do
              let i ← core.slice.Slice.iter inds
              let (b1, _) ←
                core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
                  inductive.generate_nested.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
                  i nnested
              if b1
              then
                let e ←
                  core.convert.IntoFrom.into
                    error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                    (toStr "nested inductive count mismatch")
                Result.ok (Sum.inr (core.result.Result.Err e, input2, checks1))
              else Result.ok (Sum.inl checks1)
          match s with
          | Sum.inl checks2 =>
            if nnested = 0#usize
            then
              let e ←
                core.convert.IntoFrom.into
                  error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "nested inductive block had no nested occurrences")
              Result.ok (core.result.Result.Err e, input2, checks2)
            else
              let nested ← inductive.Nested.set_nested_count val1 nnested
              let (r3, input3) ←
                inductive.Nested.recursor_names nested input2 inds recnames
              match r3 with
              | core.result.Result.Ok val2 =>
                let (auxrecnames, recmap) := val2
                let (r4, input4, c) ←
                  withSavedDeclsGenAuxReply (reply input3.env) input3
                    (checks2, nested, inds, ctors, auxrecnames, recmap)
                match r4 with
                | core.result.Result.Ok val3 =>
                  let (recursive, reflexive, result, index_levels, restored) :=
                    val3
                  let (r5, input5) ←
                    inductive.Nested.check_zero_rank nested input4 result
                  match r5 with
                  | core.result.Result.Ok _ =>
                    let (checks3, _, _, _, _, _) := c
                    let checks4 ← nbe.Store.reset_keeping_verdicts checks3
                    let s1 := alloc.vec.Vec.deref index_levels
                    let (r6, input6) ←
                      inductive.declare_inductives input5 inds recursive result
                        s1
                    let r7 ←
                      core.result.Result.map_err
                        inductive.generate_nested.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                        r6 (input6, inds, ctors, restored)
                    match r7 with
                    | core.result.Result.Ok _ =>
                      let (r8, input7, checks5) ←
                        inductive.Nested.check_original_ctors nested input6
                          checks4 inds ctors result
                      let r9 ←
                        core.result.Result.map_err
                          inductive.generate_nested.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                          r8 (input7, inds, ctors, restored)
                      match r9 with
                      | core.result.Result.Ok _ =>
                        let (r10, input8, checks6) ←
                          inductive.Nested.check_occurrences nested input7
                            checks5
                        let r11 ←
                          core.result.Result.map_err
                            inductive.generate_nested.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                            r10 (input8, inds, ctors, restored)
                        match r11 with
                        | core.result.Result.Ok _ =>
                          let i ← Slice.index_usize inds 0#usize
                          let (r12, input9) ←
                            inductive.declare_constructors input8 ctors
                              i.params
                          let r13 ←
                            core.result.Result.map_err
                              inductive.generate_nested.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                              r12 (input9, inds, ctors, restored)
                          match r13 with
                          | core.result.Result.Ok _ =>
                            let a ← parse.views.Input.context input9
                            let c1 ← lift (alloc.sync.Arc.deref a)
                            let known ← synthetic.Context.impl.known c1
                            let s2 := alloc.vec.Vec.deref restored
                            let r14 ←
                              inductive.dependencies.check input9 known inds
                                ctors s2
                            let r15 ←
                              core.result.Result.map_err
                                inductive.generate_nested.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                r14 (input9, inds, ctors, restored)
                            match r15 with
                            | core.result.Result.Ok _ =>
                              let s3 := alloc.vec.Vec.deref restored
                              let v ← inductive.without_rules s3
                              let s4 := alloc.vec.Vec.deref v
                              let (r16, input10) ← inductive.declare input9 s4
                              let r17 ←
                                core.result.Result.map_err
                                  inductive.generate_nested.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                  r16 (input10, inds, ctors, restored)
                              match r17 with
                              | core.result.Result.Ok _ =>
                                let s5 := alloc.vec.Vec.deref restored
                                let (r18, input11, checks7) ←
                                  inductive.check_all_restored input10 checks6
                                    s5
                                let r19 ←
                                  core.result.Result.map_err
                                    inductive.generate_nested.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                    r18 (input11, inds, ctors, restored)
                                match r19 with
                                | core.result.Result.Ok _ =>
                                  let s6 := alloc.vec.Vec.deref restored
                                  let (r20, input12, checks8) ←
                                    inductive.check_computation_rules input11
                                      checks7 s6
                                  let r21 ←
                                    core.result.Result.map_err
                                      inductive.generate_nested.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                      r20 (input12, inds, ctors, restored)
                                  match r21 with
                                  | core.result.Result.Ok _ =>
                                    let s7 := alloc.vec.Vec.deref restored
                                    let (input13, checks9) ←
                                      inductive.install_rules input12 checks8
                                        s7
                                    Result.ok (core.result.Result.Ok (restored,
                                      recursive, reflexive, nnested, result,
                                      index_levels), input13, checks9)
                                  | core.result.Result.Err e =>
                                    Result.ok (core.result.Result.Err e, input12,
                                      checks8)
                                | core.result.Result.Err e =>
                                  Result.ok (core.result.Result.Err e, input11,
                                    checks7)
                              | core.result.Result.Err e =>
                                Result.ok (core.result.Result.Err e, input10, checks6)
                            | core.result.Result.Err e =>
                              Result.ok (core.result.Result.Err e, input9, checks6)
                          | core.result.Result.Err e =>
                            Result.ok (core.result.Result.Err e, input9, checks6)
                        | core.result.Result.Err e =>
                          Result.ok (core.result.Result.Err e, input8, checks6)
                      | core.result.Result.Err e =>
                        Result.ok (core.result.Result.Err e, input7, checks5)
                    | core.result.Result.Err e =>
                      Result.ok (core.result.Result.Err e, input6, checks4)
                  | core.result.Result.Err e =>
                    let (checks3, _, _, _, _, _) := c
                    Result.ok (core.result.Result.Err e, input5, checks3)
                | core.result.Result.Err e =>
                  let (checks3, _, _, _, _, _) := c
                  Result.ok (core.result.Result.Err e, input4, checks3)
              | core.result.Result.Err e =>
                Result.ok (core.result.Result.Err e, input3, checks2)
          | Sum.inr t => Result.ok t
        | core.result.Result.Err e =>
          Result.ok (core.result.Result.Err e, input2, checks1)
      | core.result.Result.Err e =>
        Result.ok (core.result.Result.Err e, input2, checks1)
    | core.result.Result.Err e =>
      Result.ok (core.result.Result.Err e, input1, checks1)
  else
    let (r, input1, checks1) ←
      inductive.generate input checks inds ctors recnames
    match r with
    | core.result.Result.Ok val =>
      let (generated, recursive, reflexive, result, index_levels) := val
      Result.ok (core.result.Result.Ok (generated, recursive, reflexive, 0#usize,
        result, index_levels), input1, checks1)
    | core.result.Result.Err e =>
      Result.ok (core.result.Result.Err e, input1, checks1)

/-- Extraction pin: at `deviceReply`, `generateNestedReply` equals `inductive.generate_nested`
verbatim for every `records : inductive.BlockRecords` (by unfolding and
`with_saved_decls_gen_aux_eq_deviceReply`). -/
theorem generate_nested_eq_deviceReply
    (input : parse.Input) (checks : nbe.Store) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (recnames : Slice Std.U32)
    (records : inductive.BlockRecords) :
    generateNestedReply deviceReply input checks inds ctors recnames records =
      inductive.generate_nested input checks inds ctors recnames records := by
  sorry

section

open Leap.Refinement.Fixpoint

/-- Term-only growth preserves the forward rows and extends the saved mark chain. -/
private theorem IndFailCore.of_terms_growth {s₀ s s' : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {rows : U32 → Option env.Decl}
    (hcore : IndFailCore s₀ k g ctr s)
    (phys : RepPhysFailed s' rows) (sameEnv : s'.env = s.env)
    (shape : s' = { s with t := s'.t }) (grow : ArenasExtend s s') :
    IndFailCore s₀ k g ctr s' := by
  obtain ⟨unfailed, base, oldRows, oldPhys, forward, marks, caches⟩ := hcore
  have rowEq : oldRows = rows := by
    funext n
    exact Result.ok_injective ((oldPhys.envRows.map n).symm.trans
      ((congrArg (fun env => lookupDeclInMap env.decls n) sameEnv).symm.trans (phys.envRows.map n)))
  subst oldRows
  let next := s'.t
  have eq : s' = { s with t := next } := shape
  rw [eq] at phys grow ⊢
  refine ⟨unfailed, base.trans grow, rows, phys, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨n, raw, present, den⟩ := forward r hr
    exact ⟨n, raw, present, den.mono grow⟩
  · have old := marks.chain
    rw [List.pairwise_append] at old
    refine { marks with views := marks.views.congr rfl rfl, chain := ?_ }
    rw [List.pairwise_append]
    refine ⟨old.1, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    exact (old.2.2 x hx s.t (List.mem_singleton_self _)).trans grow.1
  · exact ⟨caches.baseHolder.grow grow.2.2.1 grow.2.2.2.1
      (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _), caches.constant⟩

private theorem BlockInputsWF.grow_bounds {s s' : parse.Input}
    {inds : List inductive.Ind} {ctors : List inductive.Ctor}
    (terms : termLen s.t.scope ≤ termLen s'.t.scope)
    (levels : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels)
    (names : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (h : BlockInputsWF s inds ctors) :
    BlockInputsWF s' inds ctors := by
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨ty, decl, cs, all⟩ := h.1 i hi
    exact ⟨DeclHandlesIn.grow_bounds terms levels ty, DeclNamesIn.grow_bound names decl,
      fun c hc => (cs c hc).trans_le names, fun n hn => (all n hn).trans_le names⟩
  · intro c hc
    obtain ⟨ty, decl, parent⟩ := h.2 c hc
    exact ⟨DeclHandlesIn.grow_bounds terms levels ty, DeclNamesIn.grow_bound names decl, parent.trans_le names⟩

private theorem BlockInputsWF.extend {s s' : parse.Input}
    {inds : List inductive.Ind} {ctors : List inductive.Ctor} {rows rows' : U32 → Option env.Decl}
    (h : BlockInputsWF s inds ctors) (pre : RepPhysFailed s rows) (post : RepPhysFailed s' rows')
    (grow : ArenasExtend s s') :
    BlockInputsWF s' inds ctors :=
  h.grow_bounds
    (arenaLen_le_of_extends pre.terms.store.terms.store.packed post.terms.store.terms.store.packed grow.2.2.1.packed)
    (arenaLen_le_of_extends pre.terms.levels.mem post.terms.levels.mem grow.2.2.2.1)
    (arenaLen_le_of_extends pre.keys.tables.1 post.keys.tables.1 grow.2.2.2.2.1)

private theorem with_saved_decls_gen_aux_reply_capture {s s' : parse.Input} {reply : DeclMapReply}
    {cap cap' : inductive.generate_nested.closure_1}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    (hcall : withSavedDeclsGenAuxReply reply s cap = .ok (r, s', cap')) :
    cap' = (cap'.1, cap.2) := by
  obtain ⟨checks, nst, inds, ctors, aux, recmap⟩ := cap
  unfold withSavedDeclsGenAuxReply at hcall
  dsimp only at hcall
  obtain ⟨⟨_, _⟩, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨answer, _, _⟩, _, hcall⟩ := bind_eq_ok hcall
  cases answer with
  | Err err =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    rfl
  | Ok result =>
    iterate 2 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    rfl

private theorem declare_recs_base {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} (table : EnvRows s.env rows) (run : inductive.declare s recs = .ok (.Ok (), s')) :
    s'.base_verdicts = s.base_verdicts := by
  unfold inductive.declare at run
  obtain ⟨iter, hi, run⟩ := bind_eq_ok run
  have shape := (declare_loop_frame _ _ _ run rfl _ table).1
  change s' = { s with env := s'.env, context := s'.context, generations := s'.generations } at shape
  rw [shape]

private theorem check_original_ctors_terms_only {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {result : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : inductive.Nested.check_original_ctors nst s checks inds ctors result = .ok (r, s', checks')) :
    s' = { s with t := s'.t } := by
  unfold inductive.Nested.check_original_ctors at call
  unwind call
  all_goals (cases Result.ok_injective call; rfl)

private theorem check_occurrences_terms_only {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : inductive.Nested.check_occurrences nst s checks = .ok (r, s', checks')) :
    s' = { s with t := s'.t } := by
  have work : ∀ n i checks c ck it c1 a b d e c2 a' b' d' e' c3 out,
      inductive.Nested.check_occurrences_loop n i checks c ck it c1 a b d e c2 a' b' d' e' c3 =
        .ok out → out.1 = i := by
    partial_induct inductive.Nested.check_occurrences_loop
    intro loop ih n i checks c ck it c1 a b d e c2 a' b' d' e' c3 out run
    unwind run
    all_goals first
      | (cases Result.ok_injective run; rfl)
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run
  unfold inductive.Nested.check_occurrences at call
  iterate 11 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨input, _, _⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have shape := work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop
  dsimp only at shape
  rw [shape]

private theorem check_all_restored_terms_only {s s' : parse.Input}
    {checks checks' : nbe.Store} {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : inductive.check_all_restored s checks recs = .ok (r, s', checks')) :
    s' = { s with t := s'.t } := by
  have work : ∀ iter inp checks out, inductive.check_all_restored_loop iter inp checks = .ok out →
      out.2.1 = { inp with t := out.2.1.t } := by
    partial_induct inductive.check_all_restored_loop
    intro loop ih iter inp checks out run
    obtain ⟨⟨o, it'⟩, _, run⟩ := bind_eq_ok run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some row =>
      obtain ⟨⟨r, checked, st⟩, check, run⟩ := bind_eq_ok run
      have shape : checked = { inp with t := checked.t } := by
        unfold inductive.check_restored at check
        unwind check
        cases Result.ok_injective check
        rfl
      cases r with
      | Err e => cases Result.ok_injective run; exact shape
      | Ok u =>
        have after := ih _ _ _ _ run
        rw [after, shape]
  unfold inductive.check_all_restored at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact work _ _ _ _ call

private theorem declare_recs_failed_core {s₀ s s' : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {recs : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (core : IndFailCore s₀ k g ctr s)
    (bounds : ∀ d ∈ recs.val, DeclNamesIn (arenaLen s.env.names) d ∧ DeclHandlesIn s.t d ∧
      ∀ str, d.kind ≠ .Quot str)
    (call : inductive.declare s recs = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ s'.env.names = s.env.names ∧ IndFailCore s₀ k g ctr s' := by
  have work : ∀ iter inp out, inductive.declare_loop iter inp = .ok out →
      IndFailCore s₀ k g ctr inp →
      (∀ d ∈ sliceRest iter, DeclNamesIn (arenaLen inp.env.names) d ∧ DeclHandlesIn inp.t d ∧
        ∀ str, d.kind ≠ .Quot str) →
      ArenasExtend inp out.2 ∧ out.2.t = inp.t ∧ out.2.env.names = inp.env.names ∧ IndFailCore s₀ k g ctr out.2 := by
    partial_induct inductive.declare_loop
    intro loop ih iter inp out run inpCore bounds
    obtain ⟨⟨o, it'⟩, next, run⟩ := bind_eq_ok run
    obtain ⟨head, tail⟩ := slice_next_rest next
    cases xs : sliceRest iter with
    | nil =>
      rw [xs] at head
      cases head
      cases Result.ok_injective run
      exact ⟨ArenasExtend.refl _, rfl, rfl, inpCore⟩
    | cons row rest =>
      rw [xs] at head tail
      cases head
      obtain ⟨cloned, copied, run⟩ := bind_eq_ok run
      obtain ⟨⟨r, placed⟩, ins, run⟩ := bind_eq_ok run
      have rowIn := bounds row (by rw [xs]; exact List.mem_cons_self)
      have cloneEq := decl_clone_eq copied
      subst cloned
      obtain ⟨grow, terms, names, afterIns⟩ := inpCore.insert_decl rowIn.1 rowIn.2.1 rowIn.2.2 ins
      cases r with
      | Err e =>
        cases Result.ok_injective run
        exact ⟨grow, terms, names, afterIns⟩
      | Ok _ =>
        obtain ⟨later, ts, ns, core⟩ := ih _ _ _ run afterIns (by
          intro d hd
          rw [terms, names]
          exact bounds d (by rw [xs]; exact List.mem_cons_of_mem _ (by rwa [tail] at hd)))
        exact ⟨grow.trans later, ts.trans terms, ns.trans names, core⟩
  unfold inductive.declare at call
  obtain ⟨iter, hi, call⟩ := bind_eq_ok call
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hi
  cases Result.ok_injective hi
  exact work _ _ _ call core (by simpa [sliceRest] using bounds)

private theorem install_rules_outer {s s' : parse.Input} {checks checks' : nbe.Store}
    {recs : Slice env.Decl} {snaps : List env.Environment}
    (journal : EnvJournaled s.env snaps) (written : s.env.written = none)
    (call : inductive.install_rules s checks recs = .ok (s', checks')) :
    s' = { s with env := s'.env } ∧ EnvJournaled s'.env snaps ∧ s'.env.written = none := by
  have work : ∀ iter inp out, inductive.install_rules_loop iter inp = .ok out →
      EnvJournaled inp.env snaps → inp.env.written = none →
      out = { inp with env := out.env } ∧ EnvJournaled out.env snaps ∧ out.env.written = none := by
    partial_induct inductive.install_rules_loop
    intro loop ih iter inp out run journal written
    obtain ⟨⟨o, it'⟩, _, run⟩ := bind_eq_ok run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl, journal, written⟩
    | some row =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨next, replace, run⟩ := bind_eq_ok run
      have journal' := inductive_replace_journaled journal replace
      unfold inductive.replace at replace
      simp only [lift, bind_ok] at replace
      obtain ⟨ev, put, replace⟩ := bind_eq_ok replace
      have fields : next = { inp with env := ev } := (Result.ok_injective replace).symm
      have written' : next.env.written = none := by
        rw [fields]
        unfold env.Environment.put at put
        simp only [written, lift, bind_ok] at put
        obtain ⟨⟨map, back⟩, borrowed, put⟩ := bind_eq_ok put
        obtain ⟨next, _, put⟩ := bind_eq_ok put
        cases Result.ok_injective put
        exact (decls_mut_back_fields borrowed next).2.2.2.2.trans written
      obtain ⟨shape, outJournal, outWritten⟩ := ih _ _ _ run journal' written'
      exact ⟨by rw [shape, fields], outJournal, outWritten⟩
  unfold inductive.install_rules at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, step, call⟩ := bind_eq_ok call
  obtain ⟨_, reset, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact work _ _ _ step journal written

private theorem install_rules_failed_core {s₀ base s s' : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {checks checks' : nbe.Store} {recs : Slice env.Decl}
    {baseRows : U32 → Option env.Decl}
    (core : IndFailCore s₀ k g ctr s)
    (baseC : RepCachesFailed base) (baseTable : EnvRows base.env baseRows)
    (baseValue : s.base_verdicts = base.base_verdicts) (baseGrow : ArenasExtend base s)
    (kept : ∀ n d, baseRows n = some d → lookupDeclInMap s.env.decls n = .ok (some d))
    (fresh : ∀ n d, baseRows n = some d → n ∉ recs.val.map (·.name))
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (bounds : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d ∧
      ∀ str, d.kind ≠ .Quot str)
    (noModelNames : ∀ d ∈ recs.val, FreshOfAccepted k s d.name)
    (call : inductive.install_rules s checks recs = .ok (s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names := by
  obtain ⟨unpoisoned, prior, rows, phys, forward, marks, caches⟩ := core
  obtain ⟨nextRows, grow, terms, outPhys, read, store, _, _⟩ := install_rules_frame phys hstore bounds call
  obtain ⟨shape, journal, written⟩ := install_rules_outer marks.journaled caches.constant.2 call
  refine ⟨grow, ⟨by rw [shape]; exact unpoisoned, prior.trans grow, nextRows, outPhys, ?_, ?_, ?_⟩, store⟩
  · intro row member
    obtain ⟨n, raw, present, denotes⟩ := forward row member
    have skip : n ∉ recs.val.map (·.name) := by
      intro hit
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hit
      exact noModelNames d hd row member (he.symm ▸ (phys.envRows.names n raw present ▸ denotes.name))
    exact ⟨n, raw, read n raw present skip, denotes.mono grow⟩
  · exact ⟨marks.mark, marks.views.congr (by rw [shape]) (by rw [shape]), by rw [shape]; exact marks.readers,
      by rw [shape]; exact marks.transaction, marks.parents, marks.owners, journal, terms.symm ▸ marks.chain,
      pairwise_snoc_extend marks.nameChain grow.2.1, by intro m hm; unfold DepUndoAt; rw [shape]; exact marks.depUndo m hm,
      by rw [shape]; exact marks.outermost, marks.depUndoDesc, marks.outermostUndo, by rw [shape]; exact marks.constant,
      ⟨marks.model.lenEq, marks.model.markBounds, marks.model.markDesc, marks.model.markRows, marks.model.markChecked⟩⟩
  · have fromBase : RowsKept base.env s'.env := by
      intro n row read
      have old := Result.ok_injective ((baseTable.map n).symm.trans read)
      have found := Result.ok_injective ((phys.envRows.map n).symm.trans (kept n row old))
      exact ⟨row, install_rules_lookup phys.envRows found (fresh n row old) call, .refl _⟩
    have full := baseGrow.trans grow
    refine ⟨?_, by rw [show s'.recording_deps = s.recording_deps by rw [shape]]; exact ⟨caches.constant.1, written⟩⟩
    rw [show s'.base_verdicts = s.base_verdicts by rw [shape], baseValue]
    exact baseC.baseHolder.grow full.2.2.1 full.2.2.2.1
      (IndexExtends.of_extends full.2.2.2.2.2) (IndexExtends.of_extends full.2.2.2.2.1) fromBase

private theorem saved_auxiliary_recursors {s s' : parse.Input} {reply : DeclMapReply}
    {checks checks' : nbe.Store} {nst : inductive.Nested} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {rec refl : Bool} {res : U32} {idx : alloc.vec.Vec U32} {rest : alloc.vec.Vec env.Decl}
    (call : withSavedDeclsGenAuxReply reply s (checks, nst, inds, ctors, aux, recmap) =
      .ok (.Ok (rec, refl, res, idx, rest), s', (checks', nst, inds, ctors, aux, recmap))) :
    ∀ d ∈ rest.val, ∀ str, d.kind ≠ .Quot str := by
  unfold withSavedDeclsGenAuxReply at call
  dsimp only at call
  obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨r, _, _⟩, auxCall, call⟩ := bind_eq_ok call
  cases r with
  | Err err =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  | Ok args =>
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    have result := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective call)).1
    subst args
    unfold inductive.generate_auxiliary at auxCall
    obtain ⟨⟨r, _, _⟩, _, auxCall⟩ := bind_eq_ok auxCall
    obtain ⟨mapped, map, auxCall⟩ := bind_eq_ok auxCall
    unfold core.result.Result.map_err at map
    cases r with
    | Err err =>
      obtain ⟨_, _, map⟩ := bind_eq_ok map
      cases Result.ok_injective map
      cases Result.ok_injective auxCall
    | Ok args =>
      cases Result.ok_injective map
      obtain ⟨generated, _, _, _, _⟩ := args
      obtain ⟨⟨levels, _⟩, _, auxCall⟩ := bind_eq_ok auxCall
      cases levels with
      | Err err => cases Result.ok_injective auxCall
      | Ok _ =>
        iterate 2 obtain ⟨_, _, auxCall⟩ := bind_eq_ok auxCall
        obtain ⟨⟨restored, _⟩, restore, auxCall⟩ := bind_eq_ok auxCall
        obtain ⟨_, map, auxCall⟩ := bind_eq_ok auxCall
        unfold core.result.Result.map_err at map
        cases restored with
        | Err err =>
          obtain ⟨_, _, map⟩ := bind_eq_ok map
          cases Result.ok_injective map
          cases Result.ok_injective auxCall
        | Ok ds =>
          cases Result.ok_injective map
          cases Result.ok_injective auxCall
          intro d hd
          exact (restore_recursors_names (recnames := generated.val.map (·.name)) restore
            (fun d hd => List.mem_append_left _ (List.mem_map_of_mem hd)) d hd).2

private theorem clearRules_bounds {s : parse.Input} {d : env.Decl}
    (row : DeclNamesIn (arenaLen s.env.names) d ∧ DeclHandlesIn s.t d ∧ ∀ str, d.kind ≠ .Quot str) :
    DeclNamesIn (arenaLen s.env.names) (clearRules d) ∧ DeclHandlesIn s.t (clearRules d) ∧
      ∀ str, (clearRules d).kind ≠ .Quot str := by
  cases h : d.kind <;> simp only [clearRules, h, DeclNamesIn, DeclHandlesIn] at row ⊢
  all_goals first
    | exact row
    | exact ⟨⟨row.1.1, row.1.2.1, row.1.2.2.1, by simp [alloc.vec.Vec.new]⟩,
        ⟨row.2.1.1, by simp [alloc.vec.Vec.new]⟩, by intro _ impossible; cases impossible⟩

private theorem clearRules_name (d : env.Decl) : (clearRules d).name = d.name := by
  cases h : d.kind <;> simp [clearRules, h]

/-- Body-level `generate_nested` (`.Generated` route, both `Arc::get_mut` branches under
`ArcReplyOK`): runs auxiliary generation under `withSavedDeclsGenAuxReply` and `check_zero_rank`,
preserving `ArenasExtend` and `IndFailCore` on both `Ok` and `Err`. After a refusal, rollback clears
the returned package verdicts, so the restored Rep obtains its package holder from that cleared state. -/
theorem inductive_generate_nested_body_frame {reply : env.Environment → DeclMapReply}
    {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result
      ((alloc.vec.Vec env.Decl) × Bool × Bool × Usize × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    {ds : List env.Decl} (hinv : BlockStagePhys s₀ k g ctr ds s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s n))
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : generateNestedReply reply s checks inds ctors recnames .Generated =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  unfold generateNestedReply at hcall
  obtain ⟨nested, _, hcall⟩ := bind_eq_ok hcall
  cases nested with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall
    obtain ⟨⟨verdict, mid, middleStore⟩, generated, hcall⟩ := bind_eq_ok hcall
    obtain ⟨grow, core, store, accepted⟩ :=
      inductive_generate_phys_frame hinv.failCore hinv.store hwf hrecn hfresh generated
    cases verdict with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨grow, core, store, fun _ _ _ _ _ _ impossible => by cases impossible⟩
    | Ok args =>
      obtain ⟨recs, rec, refl, result, idx⟩ := args
      cases Result.ok_injective hcall
      refine ⟨grow, core, store, ?_⟩
      intro ds r f nested res levels success
      cases success
      exact accepted _ _ _ _ _ rfl
  | true =>
    simp only [↓reduceIte] at hcall
    obtain ⟨⟨opened, input1, checks1⟩, opening, hcall⟩ := bind_eq_ok hcall
    obtain ⟨grow1, stage1, openedWF⟩ := nested_new_stage_phys hinv hwf opening
    cases opened with
    | Err e =>
      cases Result.ok_injective hcall
      exact ⟨grow1, stage1.failCore, stage1.store, fun _ _ _ _ _ _ impossible => by cases impossible⟩
    | Ok start =>
      obtain ⟨⟨discovered, nst, input2⟩, replaced, hcall⟩ := bind_eq_ok hcall
      obtain ⟨grow2, stage2, nstWF⟩ := nested_replace_ctors_stage_phys stage1 (openedWF _ rfl) replaced
      have grow12 := grow1.trans grow2
      cases discovered with
      | Err e =>
        cases Result.ok_injective hcall
        exact ⟨grow12, stage2.failCore, stage2.store, fun _ _ _ _ _ _ impossible => by cases impossible⟩
      | Ok u =>
        cases u
        obtain ⟨order, _, hcall⟩ := bind_eq_ok hcall
        cases order with
        | Err e =>
          cases Result.ok_injective hcall
          exact ⟨grow12, stage2.failCore, stage2.store, fun _ _ _ _ _ _ impossible => by cases impossible⟩
        | Ok order =>
          simp only [bind_ok] at hcall
          split at hcall
          · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
            cases Result.ok_injective hcall
            exact ⟨grow12, stage2.failCore, stage2.store, fun _ _ _ _ _ _ impossible => by cases impossible⟩
          · obtain ⟨nst', counted, hcall⟩ := bind_eq_ok hcall
            obtain ⟨⟨allocated, input3⟩, allocation, hcall⟩ := bind_eq_ok hcall
            have inputs2 := hwf.extend hinv.phys stage2.phys grow12
            have sizes2 := arenaLen_le_of_extends hinv.phys.keys.tables.1 stage2.phys.keys.tables.1 grow12.2.2.2.2.1
            obtain ⟨grow3, stage3, nstWF', mapping, allocatedOK⟩ :=
              nested_recursor_names_stage_phys stage2 nstWF (fun i hi => (inputs2.1 i hi).2)
                (fun n hn => (hrecn n hn).trans_le sizes2) counted allocation
            have grow123 := grow12.trans grow3
            cases allocated with
            | Err e =>
              cases Result.ok_injective hcall
              exact ⟨grow123, stage3.failCore, stage3.store, fun _ _ _ _ _ _ impossible => by cases impossible⟩
            | Ok allocated =>
              obtain ⟨aux, recmap⟩ := allocated
              obtain ⟨auxNames, auxBounds, mapBounds⟩ := allocatedOK _ _ rfl
              obtain ⟨⟨callback, input4, cap⟩, saved, hcall⟩ := bind_eq_ok hcall
              have inputs3 := hwf.extend hinv.phys stage3.phys grow123
              have bounds : ∀ p ∈ recmap.val, p.1.val < arenaLen input3.env.names ∧ p.2.val < arenaLen input3.env.names :=
                fun p hp => ⟨(mapBounds p hp).1, (mapBounds p hp).2.1⟩
              cases callback with
              | Err e =>
                obtain ⟨grow4, core, store⟩ := with_saved_decls_gen_aux_reply_refusal_frame stage3
                  nstWF' inputs3 auxBounds bounds (hreply _) saved
                cases Result.ok_injective hcall
                exact ⟨grow123.trans grow4, core, store, fun _ _ _ _ _ _ impossible => by cases impossible⟩
              | Ok callback =>
                obtain ⟨recursive, reflexive, result, indexes, restored⟩ := callback
                have captured := with_saved_decls_gen_aux_reply_capture saved
                let checks4 := cap.1
                have saved' := saved.trans (congrArg (fun c => Result.ok
                  (core.result.Result.Ok (recursive, reflexive, result, indexes, restored), input4, c)) captured)
                have fresh : ∀ n ∈ recnames.val ++ recmap.val.map Prod.snd, FreshOfAccepted k input3 n := by
                  intro n member
                  rcases List.mem_append.mp member with primary | target
                  · exact (hfresh.2.2 n primary).extend hinv.phys.keys (hrecn n primary) grow123
                  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp target
                    exact (mapBounds p hp).2.2
                obtain ⟨grow4, stage4, nst4, _, _, res4, idx4, recs4⟩ :=
                  with_saved_decls_gen_aux_reply_success_frame stage3 nstWF' inputs3 auxBounds bounds
                    auxNames fresh (hreply _) saved'
                obtain ⟨⟨rank, input5⟩, zero, hcall⟩ := bind_eq_ok hcall
                have distinct : (nst'.mapping.val.map Prod.fst).Nodup := by
                  rw [mapping]
                  exact nested_discovery_mapping_distinct opening replaced
                obtain ⟨_, grow5, _, stage5⟩ := check_zero_rank_restores_stage_phys stage4 nst4.terms distinct res4 zero
                cases rank with
                | Err e =>
                  cases Result.ok_injective hcall
                  exact ⟨((grow123.trans grow4).trans grow5), stage5.failCore, stage5.store,
                    fun _ _ _ _ _ _ impossible => by cases impossible⟩
                | Ok _ =>
                  have growTo4 := grow123.trans grow4
                  have growTo5 := growTo4.trans grow5
                  have at5 := hwf.extend hinv.phys stage5.phys growTo5
                  have levels45 := arenaLen_le_of_extends stage4.phys.terms.levels.mem stage5.phys.terms.levels.mem grow5.2.2.2.1
                  have res5 := res4.trans_le levels45
                  have idx5 : ∀ l ∈ (alloc.vec.Vec.deref indexes).val, l.val < arenaLen input5.t.u.levels :=
                    fun l hl => (idx4 l (by simpa only [vec_deref_val] using hl)).trans_le levels45
                  obtain ⟨freshChecks, reset, hcall⟩ := bind_eq_ok hcall
                  obtain ⟨⟨formers, input6⟩, declareFormers, hcall⟩ := bind_eq_ok hcall
                  have freshInds (i : inductive.Ind) (hi : i ∈ inds.val) :
                      FreshOfAccepted k input5 i.d.name :=
                    (hfresh.1 i hi).extend hinv.phys.keys (hwf.1 i hi).2.1.1 growTo5
                  obtain ⟨grow6, _, core6⟩ := declare_inductives_frame stage5.failCore
                    (fun i hi => ⟨(at5.1 i hi).1, (at5.1 i hi).2, freshInds i hi⟩) res5 idx5 declareFormers
                  have store6 : StorePhysOK freshChecks input6.t.scope input6.env.names :=
                    storePhysOK_reset_keeping_verdicts reset
                  have growTo6 := growTo5.trans grow6
                  obtain ⟨mapped, map, hcall⟩ := bind_eq_ok hcall
                  cases formers with
                  | Err e =>
                    obtain ⟨_, _, map⟩ := bind_eq_ok map
                    cases Result.ok_injective map
                    cases Result.ok_injective hcall
                    exact ⟨growTo6, core6, store6, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                  | Ok _ =>
                    cases Result.ok_injective map
                    obtain ⟨rows6, phys6, _, _, _⟩ := core6.2.2
                    have grow46 := grow5.trans grow6
                    have terms46 := arenaLen_le_of_extends stage4.phys.terms.store.terms.store.packed
                      phys6.terms.store.terms.store.packed grow46.2.2.1.packed
                    have levels46 := arenaLen_le_of_extends stage4.phys.terms.levels.mem phys6.terms.levels.mem grow46.2.2.2.1
                    have names46 := arenaLen_le_of_extends stage4.phys.keys.tables.1 phys6.keys.tables.1 grow46.2.2.2.2.1
                    have nst6 := nst4.grow_bounds terms46 levels46 names46
                    obtain ⟨⟨original, input7, store7⟩, originalCtors, hcall⟩ := bind_eq_ok hcall
                    obtain ⟨grow7, env7, phys7, store7OK, _⟩ := check_original_ctors_sim phys6 nst6
                      (hwf.extend hinv.phys phys6 growTo6) (res4.trans_le levels46) store6 originalCtors
                    have core7 := core6.of_terms_growth phys7 env7 (check_original_ctors_terms_only originalCtors) grow7
                    have growTo7 := growTo6.trans grow7
                    obtain ⟨mapped, map, hcall⟩ := bind_eq_ok hcall
                    cases original with
                    | Err e =>
                      obtain ⟨_, _, map⟩ := bind_eq_ok map
                      cases Result.ok_injective map
                      cases Result.ok_injective hcall
                      exact ⟨growTo7, core7, store7OK, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                    | Ok _ =>
                      cases Result.ok_injective map
                      have nst7 := nst6.grow_bounds
                        (arenaLen_le_of_extends phys6.terms.store.terms.store.packed
                          phys7.terms.store.terms.store.packed grow7.2.2.1.packed)
                        (arenaLen_le_of_extends phys6.terms.levels.mem phys7.terms.levels.mem grow7.2.2.2.1)
                        (by rw [env7])
                      obtain ⟨⟨occurrence, input8, store8⟩, occurrences, hcall⟩ := bind_eq_ok hcall
                      obtain ⟨grow8, env8, phys8, store8OK, _⟩ := check_occurrences_sim phys7 nst7 store7OK occurrences
                      have core8 := core7.of_terms_growth phys8 env8 (check_occurrences_terms_only occurrences) grow8
                      have growTo8 := growTo7.trans grow8
                      obtain ⟨mapped, map, hcall⟩ := bind_eq_ok hcall
                      cases occurrence with
                      | Err e =>
                        obtain ⟨_, _, map⟩ := bind_eq_ok map
                        cases Result.ok_injective map
                        cases Result.ok_injective hcall
                        exact ⟨growTo8, core8, store8OK, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                      | Ok _ =>
                        cases Result.ok_injective map
                        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
                        obtain ⟨⟨ctorsDeclared, input9⟩, declareCtors, hcall⟩ := bind_eq_ok hcall
                        have at8 := hwf.extend hinv.phys phys8 growTo8
                        obtain ⟨grow9, terms9, core9⟩ := declare_constructors_frame core8
                          (fun c hc => ⟨(at8.2 c hc).1, (at8.2 c hc).2,
                            (hfresh.2.1 c hc).extend hinv.phys.keys (hwf.2 c hc).2.1.1 growTo8⟩) declareCtors
                        obtain ⟨rows9, phys9, _, _, caches9⟩ := core9.2.2
                        have names89 := arenaLen_le_of_extends phys8.keys.tables.1 phys9.keys.tables.1 grow9.2.2.2.2.1
                        have store9OK : StorePhysOK store8 input9.t.scope input9.env.names := by
                          rw [terms9]
                          exact ⟨store8OK.termsIn, store_names_grow_bound store8OK.names names89⟩
                        have growTo9 := growTo8.trans grow9
                        obtain ⟨mapped, map, hcall⟩ := bind_eq_ok hcall
                        cases ctorsDeclared with
                        | Err e =>
                          obtain ⟨_, _, map⟩ := bind_eq_ok map
                          cases Result.ok_injective map
                          cases Result.ok_injective hcall
                          exact ⟨growTo9, core9, store9OK, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                        | Ok _ =>
                          cases Result.ok_injective map
                          iterate 3 obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
                          obtain ⟨dependency, _, hcall⟩ := bind_eq_ok hcall
                          obtain ⟨depMapped, depMap, hcall⟩ := bind_eq_ok hcall
                          cases dependency with
                          | Err e =>
                            obtain ⟨_, _, depMap⟩ := bind_eq_ok depMap
                            cases Result.ok_injective depMap
                            cases Result.ok_injective hcall
                            exact ⟨growTo9, core9, store9OK, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                          | Ok _ =>
                            cases Result.ok_injective depMap
                            let stored := alloc.vec.Vec.deref restored
                            have kinds := saved_auxiliary_recursors saved'
                            have bounds (finish : parse.Input) {rows : U32 → Option env.Decl}
                                (phys : RepPhysFailed finish rows) (grow : ArenasExtend input4 finish) :
                                ∀ d ∈ stored.val, DeclNamesIn (arenaLen finish.env.names) d ∧ DeclHandlesIn finish.t d ∧
                                  ∀ str, d.kind ≠ .Quot str := by
                              intro d hm
                              have mem : d ∈ restored.val := by simpa only [stored, vec_deref_val] using hm
                              obtain ⟨dn, dt, _⟩ := recs4 d mem
                              exact ⟨DeclNamesIn.grow_bound
                                (arenaLen_le_of_extends stage4.phys.keys.tables.1 phys.keys.tables.1 grow.2.2.2.2.1) dn,
                                DeclHandlesIn.grow_bounds
                                  (arenaLen_le_of_extends stage4.phys.terms.store.terms.store.packed
                                    phys.terms.store.terms.store.packed grow.2.2.1.packed)
                                  (arenaLen_le_of_extends stage4.phys.terms.levels.mem phys.terms.levels.mem grow.2.2.2.1) dt,
                                kinds d mem⟩
                            have grow49 := grow46.trans (grow7.trans (grow8.trans grow9))
                            obtain ⟨bare, strip, hcall⟩ := bind_eq_ok hcall
                            have bareValues : bare.val = stored.val.map clearRules := without_rules_val strip
                            obtain ⟨⟨recDeclared, input10⟩, declareRecs, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨grow10, terms10, names10, core10⟩ := declare_recs_failed_core core9
                              (recs := alloc.vec.Vec.deref bare) (by
                                intro d hd
                                rw [vec_deref_val, bareValues, List.mem_map] at hd
                                obtain ⟨row, mem, rfl⟩ := hd
                                exact clearRules_bounds (bounds input9 phys9 grow49 row mem)) declareRecs
                            have store10OK : StorePhysOK store8 input10.t.scope input10.env.names :=
                              by rwa [terms10, names10]
                            have growTo10 := growTo9.trans grow10
                            obtain ⟨mapped, map, hcall⟩ := bind_eq_ok hcall
                            cases recDeclared with
                            | Err e =>
                              obtain ⟨_, _, map⟩ := bind_eq_ok map
                              cases Result.ok_injective map
                              cases Result.ok_injective hcall
                              exact ⟨growTo10, core10, store10OK, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                            | Ok _ =>
                              cases Result.ok_injective map
                              have freshRows : ∀ n d, rows9 n = some d → n ∉ stored.val.map (·.name) := by
                                have absent := declare_rows_new_names phys9.envRows declareRecs
                                simpa only [vec_deref_val, bareValues, List.map_map,
                                  Function.comp_def, clearRules_name] using absent
                              obtain ⟨_, declaredTable, declaredKept⟩ := declare_rows_existing_rows phys9.envRows declareRecs
                              have base10 : input10.base_verdicts = input9.base_verdicts :=
                                (declare_recs_base phys9.envRows declareRecs)
                              obtain ⟨_, phys10, _, _, _⟩ := core10.2.2
                              have grow410 := grow49.trans grow10
                              obtain ⟨⟨typeChecked, input11, store11⟩, checkTypes, hcall⟩ := bind_eq_ok hcall
                              obtain ⟨grow11, env11, phys11, store11OK, _⟩ := check_all_restored_phys_frame
                                phys10 (fun d hd => ⟨(bounds input10 phys10 grow410 d hd).2.1,
                                  (bounds input10 phys10 grow410 d hd).1⟩) store10OK checkTypes
                              have shape11 := check_all_restored_terms_only checkTypes
                              have core11 := core10.of_terms_growth phys11 env11 shape11 grow11
                              have growTo11 := growTo10.trans grow11
                              obtain ⟨mapped, map, hcall⟩ := bind_eq_ok hcall
                              cases typeChecked with
                              | Err e =>
                                obtain ⟨_, _, map⟩ := bind_eq_ok map
                                cases Result.ok_injective map
                                cases Result.ok_injective hcall
                                exact ⟨growTo11, core11, store11OK, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                              | Ok _ =>
                                cases Result.ok_injective map
                                have grow411 := grow410.trans grow11
                                obtain ⟨⟨rulesChecked, input12, store12⟩, checkRules, hcall⟩ := bind_eq_ok hcall
                                have track5 : CacheTracked input5 := by
                                  let route := SpellingRouteTotal.idle stage5.marks.views.current stage5.marks.views.localMap.1
                                  let total := NameMapTotal.of_unpacked stage5.phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
                                  exact ⟨input5, CacheTrack.start stage5.context route total stage5.phys.envRows stage5.phys.keys.tables⟩
                                have track6 := (declareInductivesFrame declareFormers track5).1
                                have shape7 := check_original_ctors_terms_only originalCtors
                                have shape8 := check_occurrences_terms_only occurrences
                                have track8 : CacheTracked input8 := track6.congr
                                  (by rw [shape8, shape7]) (by rw [shape8, shape7])
                                  (by rw [shape8, shape7]) (by rw [shape8, shape7])
                                have track9 := declare_constructors_trackP cacheTracked_trackPred declareCtors track8
                                have track10 := declare_trackP cacheTracked_trackPred declareRecs track9
                                have track11 : CacheTracked input11 := track10.congr env11
                                  (by rw [shape11]) (by rw [shape11]) (by rw [shape11])
                                have ctx11 := cached_context_names_in track11.cached phys11.envRows phys11.keys.tables track11.total track11.route
                                obtain ⟨grow12, env12, phys12, store12OK, _⟩ :=
                                  check_computation_rules_phys_frame phys11 ctx11
                                    (fun d hd => ⟨(bounds input11 phys11 grow411 d hd).2.1,
                                      (bounds input11 phys11 grow411 d hd).1⟩) store11OK checkRules
                                have shape12 := check_computation_rules_frame checkRules
                                have core12 := core11.of_terms_growth phys12 env12 shape12 grow12
                                have growTo12 := growTo11.trans grow12
                                obtain ⟨mapped, map, hcall⟩ := bind_eq_ok hcall
                                cases rulesChecked with
                                | Err e =>
                                  obtain ⟨_, _, map⟩ := bind_eq_ok map
                                  cases Result.ok_injective map
                                  cases Result.ok_injective hcall
                                  exact ⟨growTo12, core12, store12OK, fun _ _ _ _ _ _ impossible => by cases impossible⟩
                                | Ok _ =>
                                  cases Result.ok_injective map
                                  have grow412 := grow411.trans grow12
                                  obtain ⟨⟨input13, store13⟩, install, hcall⟩ := bind_eq_ok hcall
                                  obtain ⟨grow13, core13, store13OK⟩ := install_rules_failed_core core12 caches9 phys9.envRows
                                    (by rw [shape12, shape11]; exact base10) (grow10.trans (grow11.trans grow12))
                                    (fun n d hv => by rw [env12, env11, declaredTable.map, declaredKept n d hv]) freshRows store12OK
                                    (fun d hd => ⟨(bounds input12 phys12 grow412 d hd).2.1,
                                      (bounds input12 phys12 grow412 d hd).1,
                                      (bounds input12 phys12 grow412 d hd).2.2⟩)
                                    (by
                                      intro d hd
                                      have member : d ∈ restored.val := by simpa only [stored, vec_deref_val] using hd
                                      exact (recs4 d member).2.2.extend stage4.phys.keys (recs4 d member).1.1 grow412) install
                                  cases Result.ok_injective hcall
                                  refine ⟨growTo12.trans grow13, core13, store13OK, ?_⟩
                                  intro ds rr rf nested res idx accepted
                                  cases accepted
                                  obtain ⟨_, phys13, _, _, _⟩ := core13.2.2
                                  have grow413 := grow412.trans grow13
                                  have levels413 := arenaLen_le_of_extends stage4.phys.terms.levels.mem phys13.terms.levels.mem
                                    grow413.2.2.2.1
                                  refine ⟨?_, res4.trans_le levels413, fun l hl => (idx4 l hl).trans_le levels413⟩
                                  intro d hd
                                  have mem : d ∈ stored.val := by simpa only [stored, vec_deref_val] using hd
                                  exact ⟨(bounds _ phys13 grow413 d mem).1, (bounds _ phys13 grow413 d mem).2.1⟩

end

/-- Verbatim body-level extraction of `inductive.check_block_with_store` (`Funs.lean:83424-83580`)
with only `inductive.generate_nested` replaced by `generateNestedReply reply`. -/
def checkBlockWithStoreReply (reply : env.Environment → DeclMapReply) (input : parse.Input)
    (checks : nbe.Store) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
    (header : inductive.BlockHeader) (recursors : inductive.BlockRecords) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input × nbe.Store) := do
  let s := alloc.vec.Vec.deref inds
  let s1 := alloc.vec.Vec.deref ctors
  let r ← inductive.check_block_closed input s s1 recursors
  match r with
  | core.result.Result.Ok _ =>
    let s2 := alloc.vec.Vec.deref inds
    let s3 := alloc.vec.Vec.deref ctors
    let (r1, input1) ← inductive.check_block_literals input s2 s3 recursors
    match r1 with
    | core.result.Result.Ok _ =>
      let s4 : _root_.Sum (_ × inductive.BlockRecords × _) ((core.result.Result
        Unit (error_ast.Error error.Diagnostic)) × _ × _) ←
        match recursors with
        | inductive.BlockRecords.Generated =>
          do
          let s5 := alloc.vec.Vec.deref inds
          let s6 := alloc.vec.Vec.deref ctors
          let s7 ← lift (Array.to_slice (Std.Array.empty inductive.Rec))
          let r2 ← inductive.reserve_names input1 s5 s6 s7
          match r2 with
          | core.result.Result.Ok val =>
            Result.ok (Sum.inl (input1, inductive.BlockRecords.Generated, val))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e, input1, checks))
        | inductive.BlockRecords.Export recs =>
          do
          let s5 := alloc.vec.Vec.deref inds
          let s6 := alloc.vec.Vec.deref ctors
          let s7 := alloc.vec.Vec.deref recs
          let r2 ← inductive.reserve_names input1 s5 s6 s7
          match r2 with
          | core.result.Result.Ok val => Result.ok (Sum.inl (input1, recursors, val))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e, input1, checks))
      match s4 with
      | Sum.inl t =>
        let (input2, recursors1, used) := t
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            inductive.Ind) inds 0#usize
        let s5 := alloc.vec.Vec.deref inds
        let s6 := alloc.vec.Vec.deref header.ps
        let s7 := alloc.vec.Vec.deref header.names
        let r2 ← inductive.check_ind_metadata s5 header.np s6 s7 i.d.unsafe_
        match r2 with
        | core.result.Result.Ok _ =>
          let s8 := alloc.vec.Vec.deref ctors
          let s9 := alloc.vec.Vec.deref header.ps
          let s10 := alloc.vec.Vec.deref header.names
          let s11 := alloc.vec.Vec.deref header.levels
          let r3 ←
            inductive.check_ctor_params input2 s8 s9 header.np s10 s11
              i.d.unsafe_
          match r3 with
          | core.result.Result.Ok _ =>
            let s12 := alloc.vec.Vec.deref inds
            let s13 := alloc.vec.Vec.deref ctors
            let r4 ← inductive.reject_block_nested_names input2 s12 s13
            match r4 with
            | core.result.Result.Ok _ =>
              let s14 := alloc.vec.Vec.deref header.names
              let (recnames, input3) ←
                inductive.reserved_recursor_names input2 s14
              let s15 := alloc.vec.Vec.deref recnames
              let s16 := alloc.vec.Vec.deref header.names
              let s17 := alloc.vec.Vec.deref ctors
              let r5 ← inductive.check_recursor_names input3 s15 s16 s17
              match r5 with
              | core.result.Result.Ok _ =>
                let s18 := alloc.vec.Vec.deref inds
                let s19 := alloc.vec.Vec.deref ctors
                let s20 := alloc.vec.Vec.deref recnames
                let (r6, input4, checks1) ←
                  generateNestedReply reply input3 checks s18 s19 s20
                    recursors1
                match r6 with
                | core.result.Result.Ok val =>
                  let (generated, recursive, reflexive, nested, result,
                    index_levels) :=
                    val
                  match recursors1 with
                  | inductive.BlockRecords.Generated =>
                    let iter ←
                      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
                        alloc.alloc.Global generated
                    let used1 ← inductive.check_block_with_store_loop iter used
                    let s21 := alloc.vec.Vec.deref inds
                    let s22 := alloc.vec.Vec.deref index_levels
                    let input5 ←
                      inductive.install_inductive_metadata input4 s21 recursive
                        reflexive nested result s22
                    let (r7, input6) ← inductive.validate_all input5 used1
                    let r8 ←
                      core.result.Result.map_err
                        inductive.check_block_with_store.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                        r7 (input6, inds, ctors, generated)
                    Result.ok (r8, input6, checks1)
                  | inductive.BlockRecords.Export recs =>
                    let s21 := alloc.vec.Vec.deref inds
                    let i1 ← core.slice.Slice.iter s21
                    let (b, _) ←
                      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
                        inductive.check_block_with_store.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
                        i1 (recursive, reflexive)
                    if b
                    then
                      let s22 := alloc.vec.Vec.deref inds
                      let s23 := alloc.vec.Vec.deref ctors
                      let s24 := alloc.vec.Vec.deref generated
                      let e ←
                        core.convert.IntoFrom.into
                          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                          (toStr "recursion metadata mismatch")
                      let e1 ← inductive.package_error input4 s22 s23 s24 e
                      Result.ok (core.result.Result.Err e1, input4, checks1)
                    else
                      let s22 := alloc.vec.Vec.deref recs
                      let s23 := alloc.vec.Vec.deref generated
                      let s24 := alloc.vec.Vec.deref header.names
                      let (r7, input5) ←
                        inductive.verify_recs input4 s22 s23 s24
                      let r8 ←
                        core.result.Result.map_err
                          inductive.check_block_with_store.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                          r7 (input5, inds, ctors, generated)
                      match r8 with
                      | core.result.Result.Ok _ =>
                        let s25 := alloc.vec.Vec.deref inds
                        let s26 := alloc.vec.Vec.deref index_levels
                        let input6 ←
                          inductive.install_inductive_metadata input5 s25
                            recursive reflexive nested result s26
                        let (r9, input7) ← inductive.validate_all input6 used
                        let r10 ←
                          core.result.Result.map_err
                            inductive.check_block_with_store.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                            r9 (input7, inds, ctors, generated)
                        Result.ok (r10, input7, checks1)
                      | core.result.Result.Err _ => Result.ok (r8, input5, checks1)
                | core.result.Result.Err e =>
                  Result.ok (core.result.Result.Err e, input4, checks1)
              | core.result.Result.Err _ => Result.ok (r5, input3, checks)
            | core.result.Result.Err _ => Result.ok (r4, input2, checks)
          | core.result.Result.Err _ => Result.ok (r3, input2, checks)
        | core.result.Result.Err _ => Result.ok (r2, input2, checks)
      | Sum.inr t => Result.ok t
    | core.result.Result.Err _ => Result.ok (r1, input1, checks)
  | core.result.Result.Err _ => Result.ok (r, input, checks)

/-- Extraction pin: at `deviceReply`, `checkBlockWithStoreReply` equals
`inductive.check_block_with_store` verbatim for every `recursors : inductive.BlockRecords`
(by unfolding and `generate_nested_eq_deviceReply`). -/
theorem check_block_with_store_eq_deviceReply
    (input : parse.Input) (checks : nbe.Store) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (recursors : inductive.BlockRecords) :
    checkBlockWithStoreReply deviceReply input checks inds ctors header recursors =
      inductive.check_block_with_store input checks inds ctors header recursors := by
  sorry

/-- Verbatim body-level extraction of `inductive.check_block` (`Funs.lean:83582-83593`) with only
`inductive.check_block_with_store` replaced by `checkBlockWithStoreReply reply`. -/
def checkBlockReply (reply : env.Environment → DeclMapReply) (input : parse.Input)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
    (header : inductive.BlockHeader) (recursors : inductive.BlockRecords) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input) := do
  let (checks, input1) ← parse.Input.take_package_store input
  let (result, input2, checks1) ←
    checkBlockWithStoreReply reply input1 checks inds ctors header recursors
  let input3 ← parse.Input.return_package_verdicts input2 checks1
  Result.ok (result, input3)

/-- Extraction pin: at `deviceReply`, `checkBlockReply` equals `inductive.check_block` verbatim
for every `recursors : inductive.BlockRecords` (by unfolding and
`check_block_with_store_eq_deviceReply`). -/
theorem check_block_eq_deviceReply
    (input : parse.Input) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (recursors : inductive.BlockRecords) :
    checkBlockReply deviceReply input inds ctors header recursors =
      inductive.check_block input inds ctors header recursors := by
  sorry

/-- Body-level `check_block_with_store` (`.Generated` route, both `Arc::get_mut` branches), m3 §1.6: from the
package store taken from a represented input, S0 either refuses with the failed core or is accepted and establishes the §2.4 stage invariant,
from which `inductive_generate_nested_body_frame`, `install_inductive_metadata_frame` and `validate_all_frame`
preserve `ArenasExtend`, `IndFailCore` and `StorePhysOK` on every result. -/
theorem check_block_with_store_body_frame {reply : env.Environment → DeclMapReply}
    {s₀ s₁ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hext₀ : ArenasExtend s₀ s₁) (hrep : Rep s₁ k g ctr)
    (htake : parse.Input.take_package_store s₁ = .ok (checks, s))
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : checkBlockWithStoreReply reply s checks inds ctors header .Generated =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- Body-level `check_block` (`.Generated` route, both `Arc::get_mut` branches): wraps
`check_block_with_store_body_frame` with `take_package_store_frame` and
`return_package_verdicts_frame`. -/
theorem inductive_check_block_body_frame {reply : env.Environment → DeclMapReply}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hext₀ : ArenasExtend s₀ s) (hrep : Rep s k g ctr)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : checkBlockReply reply s inds ctors header .Generated = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  unfold checkBlockReply at hcall
  obtain ⟨⟨checks, taken⟩, htake, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨result, checked, checks'⟩, hcheck, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨returned, hreturn, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  have hcore := IndFailCore.of_rep_extend hext₀ hrep
  obtain ⟨hext, _, henv, hcore₁, _⟩ := take_package_store_frame hcore htake
  obtain ⟨_, hphys, _, _, _⟩ := hcore.2.2
  obtain ⟨_, hphys₁, _, _, _⟩ := hcore₁.2.2
  have termsLe : termLen s.t.scope ≤ termLen taken.t.scope :=
    arenaLen_le_of_extends hphys.terms.store.terms.store.packed
      hphys₁.terms.store.terms.store.packed hext.2.2.1.packed
  have levelsLe : arenaLen s.t.u.levels ≤ arenaLen taken.t.u.levels :=
    arenaLen_le_of_extends hphys.terms.levels.mem hphys₁.terms.levels.mem hext.2.2.2.1
  have handles (d : env.Decl) (hd : DeclHandlesIn s.t d) : DeclHandlesIn taken.t d := by
    refine ⟨Nat.lt_of_lt_of_le hd.1 termsLe, ?_⟩
    have hk := hd.2
    cases hknd : d.kind <;> simp only [hknd] at hk ⊢
    all_goals first
      | exact True.intro
      | exact Nat.lt_of_lt_of_le hk termsLe
      | exact ⟨Nat.lt_of_lt_of_le hk.1 levelsLe, Nat.lt_of_lt_of_le hk.2 levelsLe⟩
      | exact fun rule mem => Nat.lt_of_lt_of_le (hk rule mem) termsLe
  have hwf₁ : BlockInputsWF taken inds.val ctors.val := by
    refine ⟨fun ind mem => ?_, fun ctor mem => ?_⟩
    · obtain ⟨handle, bound⟩ := hwf.1 ind mem
      exact ⟨handles ind.d handle, by simpa only [henv] using bound⟩
    · obtain ⟨handle, bound⟩ := hwf.2 ctor mem
      exact ⟨handles ctor.d handle, by simpa only [henv] using bound⟩
  have hhdr₁ : BlockHeaderWF taken header := by
    refine ⟨?_, ?_, fun lv mem => Nat.lt_of_lt_of_le (hhdr.2.2 lv mem) levelsLe⟩
    · simpa only [henv] using hhdr.1
    · simpa only [henv] using hhdr.2.1
  obtain ⟨hext₁, hcore₂, _⟩ :=
    check_block_with_store_body_frame hext₀ hrep htake hwf₁ hhdr₁ hreply hcheck
  obtain ⟨rfl, hcore₃⟩ := return_package_verdicts_frame hcore₂ hreturn
  exact ⟨Layered.Sim.ArenasExtend.trans hext hext₁, hcore₃⟩

/-- §2.6 body-level unsafe inductive blocks (`.Generated` route, both `Arc::get_mut` branches):
produces `Model.RowsOf` (via `BlockUnsafeLayout`, with `ReservedOK`, row flags, `nst`, and
recursor names `T.rec` / `T₀.rec_{a+1}`) and vacuous `Model.Checks` without constructing `BlockSyn`. -/
theorem inductive_unsafe_block_body_sim {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hunsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-! ### §2.9 `RefsInCone` decomposition for safe inductive blocks (`stateful-layer-m3-inductive.md`) -/

/-- A name is cone-reachable from `d.mentions ++ sp` in `logical before`, or is a stage row of the
block (`blockHeads`) or a private auxiliary head (`privHeads`). -/
def ConeReachable (before : List Model.Entry) (d : Model.Decl) (sp : List Model.Name)
    (blockHeads privHeads : List Model.Name) (n : Model.Name) : Prop :=
  n ∈ blockHeads ∨ n ∈ privHeads ∨ n ∈ d.mentions ∨ n ∈ sp ∨
    ∃ r ∈ Model.cone sp before d List.nil, r.name = n

/-- All 14 optional name slots of `nbe.Known` (`Types.lean:337-351`). -/
def Known.slots (known : nbe.Known) : List (Option U32) :=
  [known.nat, known.nat_zero, known.nat_succ, known.string, known.string_of_list,
   known.char_, known.char_of_nat, known.list, known.list_nil, known.list_cons,
   known.bool_true, known.bool_false, known.eager_reduce, known.and]

/-- Every populated slot of `known : nbe.Known` denotes a `ConeReachable` name. -/
def KnownConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (known : nbe.Known) : Prop :=
  ∀ opt ∈ Known.slots known, ∀ h, opt = some h →
    ∃ nm, DenotesName s h nm ∧ ConeReachable before d sp blockHeads privHeads nm

/-- Every populated slot of `ctx.known` and `ctx.names` denotes a `ConeReachable` name. -/
def ContextConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (ctx : synthetic.Context) : Prop :=
  KnownConeClosed s before d sp blockHeads privHeads ctx.known ∧
  ∀ opt ∈ ctx.names.val, ∀ h, opt = some h →
    ∃ nm, DenotesName s h nm ∧ ConeReachable before d sp blockHeads privHeads nm

/-- Shared row-table cone closure (matching every `Row.refs` edge the engine or `dependencies::check`
reads: `raw.ty`, safe `.Definition` values, `.Inductive` `ctors`/`all`, `.Constructor` `parent`,
and `.Recursor` `ind`/`rule.ctor`/`rule.rhs`). -/
def RowsConeClosed (s : parse.Input) (rows : U32 → Option env.Decl)
    (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) : Prop :=
  ∀ n raw nm, rows n = some raw → DenotesName s n nm →
    ConeReachable before d sp blockHeads privHeads nm →
    (∀ tm, DenotesTerm s raw.ty tm →
      ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ val h, raw.kind = .Definition val h → raw.unsafe_ = false → raw.«partial» = false →
      ∀ tm, DenotesTerm s val tm →
        ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ ps ix ctors rec refl nst all res idx,
      raw.kind = .Inductive ps ix ctors rec refl nst all res idx →
      (∀ c ∈ ctors.val, ∃ m, DenotesName s c m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
      (∀ a ∈ all.val, ∃ m, DenotesName s a m ∧ ConeReachable before d sp blockHeads privHeads m)) ∧
    (∀ parent ps flds, raw.kind = .Constructor parent ps flds →
      ∃ m, DenotesName s parent m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ ps ix mt mn rules rk ind, raw.kind = .Recursor ps ix mt mn rules rk ind →
      (∃ m, DenotesName s ind m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
      ∀ rl ∈ rules.val,
        (∃ m, DenotesName s rl.ctor m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
        ∀ tm, DenotesTerm s rl.rhs tm →
          ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m)

/-- Value-level and local-let cone closure inside `nbe::Store`:
- every `Name` and `Expr` stored in `st.vals` (neutral `Const`/`Proj` heads, both `dom` and `body`
  of `Lam`/`Pi`, `body` of `LamType`, and the `Expr` of `Str`) mentions only `ConeReachable` names;
- every raw let-value `loc.value = some val` in `st.locals` (`nbe.rs:510-516, 4081-4085`) mentions
  only `ConeReachable` names.
(`Slot.whnf_or_domain` and `Slot.red` are `V` indices pointing back into `st.vals`; `Sort` carries
a level and `Nat` indexes `st.nats`.) -/
def StoreConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (st : nbe.Store) : Prop :=
  (∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ =>
      ∃ nm, DenotesName s n nm ∧ ConeReachable before d sp blockHeads privHeads nm
    | .Lam dom _ body | .Pi dom _ body =>
      (∀ tm, DenotesTerm s dom tm →
        ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
      (∀ tm, DenotesTerm s body tm →
        ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm)
    | .LamType _ _ body | .Str body =>
      ∀ tm, DenotesTerm s body tm →
        ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm
    | _ => True) ∧
  (∀ loc ∈ st.locals.val, ∀ val, loc.value = some val →
    ∀ tm, DenotesTerm s val tm →
      ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm)

/-- Active engine context (`en.env = s.env`, `en.locals`, `RowsConeClosed`, `en.known`,
`en.context`, and resolved spellings in `sp`) stays within `ConeReachable` so unfolding
definitions, locals, projections (`projection_type`/`k_constructor`/`reducible_structure`),
ι-rules, or literal/native names never escapes the cone. -/
def EngineConeClosed (s : parse.Input) (rows : U32 → Option env.Decl)
    (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (en : nbe.Engine) : Prop :=
  en.env = s.env ∧
  en.context.live = false ∧
  (∀ loc ∈ en.locals.val, ∀ tm, DenotesTerm { s with t := en.t } loc.1 tm →
    ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
  (∀ loc ∈ en.locals.val, ∀ val, loc.2 = some val → ∀ tm, DenotesTerm { s with t := en.t } val tm →
    ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
  RowsConeClosed { s with t := en.t } rows before d sp blockHeads privHeads ∧
  KnownConeClosed s before d sp blockHeads privHeads en.known ∧
  ContextConeClosed s before d sp blockHeads privHeads en.context ∧
  (∀ n nm, DenotesName s n nm →
    (∃ r, rows n = some r ∧ nm ∈ Model.spelledNames) →
    nm ∈ sp ∨ nm ∈ blockHeads ∨ nm ∈ privHeads)

/-- §2.9 item 2a (`Proof.Core.induct`): core `Engine` evaluation preserves `StoreConeClosed`
whenever every constant in the input term, active `en.locals`, active `rows`, `en.known`,
`en.context`, and resolved context spellings `sp` is `ConeReachable` (valid both outside and inside
`with_saved_decls`, requiring no `Rep`). -/
theorem core_preserves_storeConeClosed {s : parse.Input} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32} {tm : Model.Term}
    {r : core.result.Result nbe.V nbe.Fail}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows en)
    (hden : DenotesTerm { s with t := en.t } e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads en)
    (hst : StoreConeClosed { s with t := en.t } before d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.eval en envId e = .ok (r, en')) :
    StoreConeClosed { s with t := en'.t } before d sp blockHeads privHeads en'.s := by
  sorry

/-- §2.9 item 2b (`Proof.Quote` induct): quoting any value from a `StoreConeClosed` store emits
a term whose constant mentions all satisfy `ConeReachable`. -/
theorem quote_preserves_coneReachable {s : parse.Input} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {out : U32} {outTm : Model.Term}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows en)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads en)
    (hst : StoreConeClosed { s with t := en.t } before d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.quote en v = .ok (.Ok out, en'))
    (hden : DenotesTerm { s with t := en'.t } out outTm) :
    ∀ n ∈ outTm.mentions, ConeReachable before d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2c (`check.Checker.whnf` footprint): WHNF preserves `StoreConeClosed` and emits a
term whose constant mentions all stay inside `ConeReachable`. -/
theorem checker_whnf_cone_reachable {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e out : U32} {tm outTm : Model.Term}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows ck.en)
    (hden : DenotesTerm { s with t := ck.en.t } e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads ck.en)
    (hst : StoreConeClosed { s with t := ck.en.t } before d sp blockHeads privHeads ck.en.s)
    (hcall : check.Checker.whnf ck e = .ok (.Ok out, ck'))
    (hout : DenotesTerm { s with t := ck'.en.t } out outTm) :
    StoreConeClosed { s with t := ck'.en.t } before d sp blockHeads privHeads ck'.en.s ∧
    ∀ n ∈ outTm.mentions, ConeReachable before d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2d (`check.Checker.infer` footprint): type inference preserves `StoreConeClosed` and
emits a type whose constant mentions all stay inside `ConeReachable`. -/
theorem checker_infer_cone_reachable {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e out : U32} {chk : Bool} {tm outTm : Model.Term}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows ck.en)
    (hden : DenotesTerm { s with t := ck.en.t } e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads ck.en)
    (hst : StoreConeClosed { s with t := ck.en.t } before d sp blockHeads privHeads ck.en.s)
    (hcall : check.Checker.infer ck e chk = .ok (.Ok out, ck'))
    (hout : DenotesTerm { s with t := ck'.en.t } out outTm) :
    StoreConeClosed { s with t := ck'.en.t } before d sp blockHeads privHeads ck'.en.s ∧
    ∀ n ∈ outTm.mentions, ConeReachable before d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2 (set-level glue): any output whose mentions fall in `sp`, an input term, or the
cone stays in `ConeReachable`. -/
theorem engine_output_cone_reachable {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    {inputs : List Model.Term} {out : Model.Term}
    (_hrep : Rep s k g ctr)
    (hin : ∀ t ∈ inputs, ∀ n ∈ t.mentions, ConeReachable k.entries d sp blockHeads privHeads n)
    (hfoot : ∀ n ∈ out.mentions, n ∈ sp ∨ (∃ t ∈ inputs, n ∈ t.mentions) ∨
      ∃ r ∈ Model.cone sp k.entries d List.nil, r.name = n) :
    ∀ n ∈ out.mentions, ConeReachable k.entries d sp blockHeads privHeads n := by
  intro n hn
  rcases hfoot n hn with hsp | ⟨t, ht, hnt⟩ | hcone
  · exact Or.inr (Or.inr (Or.inr (Or.inl hsp)))
  · exact hin t ht n hnt
  · exact Or.inr (Or.inr (Or.inr (Or.inr hcone)))

/-- §2.9 item 4: every container former and constructor head recorded for a nested occurrence is
reached along `Row.refs` from the constructor type after `expose_head`, so its former, constructors,
and expanded roots stay inside `ConeReachable`. -/
theorem nested_container_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {cFormer : Model.Name} {rF : Model.Row}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (hc : ConeReachable before d sp blockHeads privHeads cFormer)
    (hmem : rF ∈ Model.logical before) (hname : rF.name = cFormer) :
    ∀ n ∈ rF.refs, ConeReachable before d sp blockHeads privHeads n := by
  have hrF : rF ∈ Model.cone sp before d List.nil := by
    have ⟨hnb, hnp⟩ := hdisj rF hmem
    rcases hc with hb | hp | hm | hsp | ⟨r, hr, hrn⟩
    · exact absurd (hname ▸ hb) hnb
    · exact absurd (hname ▸ hp) hnp
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hm])
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hsp])
    · obtain ⟨_, hrS⟩ := Model.mem_cone_iff.mp hr
      exact Model.mem_cone_iff.mpr ⟨hmem, by rw [hname, ← hrn]; exact hrS⟩
  intro n hn
  obtain ⟨r', hr'mem, hr'n⟩ := hclosed rF hmem n hn
  have hr'cone : r' ∈ Model.cone sp before d List.nil :=
    Model.cone_closed_refs hrF (by rw [hr'n]; exact hn) hr'mem
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hr'cone, hr'n⟩)))

/-- §2.9 item 3 (set-level glue): one step whose new mentions come from `r.refs` of a row named in
`t` preserves `ConeReachable`. -/
theorem expose_head_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {t t' : Model.Term}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (ht : ∀ n ∈ t.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hstep : ∀ n ∈ t'.mentions, n ∈ t.mentions ∨
      ∃ r ∈ Model.logical before, r.name ∈ t.mentions ∧ n ∈ r.refs) :
    ∀ n ∈ t'.mentions, ConeReachable before d sp blockHeads privHeads n := by
  intro n hn
  rcases hstep n hn with hm | ⟨r, hrmem, hrt, hrn⟩
  · exact ht n hm
  · exact nested_container_cone_reachable hdisj hclosed (ht r.name hrt) hrmem rfl n hrn

/-- §2.9 item 3a (`inductive.expose_head` kernel footprint): unfolding a safe non-partial
definition head introduces only names from that definition row's `refs` (valid inside
`check_ctors` and `with_saved_decls`, requiring no `Rep`). -/
theorem expose_head_footprint {s : parse.Input} {k : Model.K}
    {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e e' : U32} {t t' : Model.Term}
    (hp : EnginePhysOK rows ck.en)
    (henv : ck.en.env = s.env)
    (hrows : ∀ n raw val hints, rows n = some raw → raw.kind = .Definition val hints →
      raw.unsafe_ = false → raw.«partial» = false →
      ∃ r ∈ Model.logical k.entries, DenotesRow { s with t := ck.en.t } raw r)
    (hden : DenotesTerm { s with t := ck.en.t } e t)
    (hcall : inductive.expose_head ck e = .ok (some e', ck'))
    (hden' : DenotesTerm { s with t := ck'.en.t } e' t') :
    ∀ n ∈ t'.mentions, n ∈ t.mentions ∨
      ∃ r ∈ Model.logical k.entries, r.name ∈ t.mentions ∧ n ∈ r.refs := by
  sorry

/-- §2.9 item 3b (`inductive.unannotated` kernel footprint): stripping unary/binary gadget
applications returns a subterm of `ty`, introducing no new constant names. -/
theorem unannotated_footprint {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty e' : U32} {t t' : Model.Term}
    (hp : EnginePhysOK rows ck.en)
    (hden : DenotesTerm { s with t := ck.en.t } ty t)
    (hcall : inductive.unannotated ck ty = .ok (e', ck'))
    (hden' : DenotesTerm { s with t := ck'.en.t } e' t') :
    ∀ n ∈ t'.mentions, n ∈ t.mentions := by
  intro n hn
  obtain ⟨raw, hraw⟩ := DenotesTerm.exists_raw hden
  obtain ⟨g, hck, -, -, hloop⟩ := Layered.Check.unannotated_ok (phys_termStoreWF hp) hcall
  subst hck
  obtain ⟨raw', hraw', hun⟩ := hloop raw hraw
  obtain ⟨h, hh, hhn⟩ :=
    RawTermDenotes.mentions_subset (s := { s with t := ck.en.t }) hraw' hden' n hn
  obtain ⟨m, hm, hmn⟩ := RawTermDenotes.nameHandles_mem hraw hden h
    (Layered.Check.Unannotates.nameHandles hun h hh)
  rw [DenotesName.functional hmn hhn] at hm
  exact hm


/-- §2.9 item 3c (`term.Terms.subst` kernel footprint): substituting `val` for bound 0 mentions
only constants already in `e` or `val`. -/
theorem subst_footprint {s : parse.Input} {t' : term.Terms} {e val out : U32}
    {tm valTm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm) (hv : DenotesTerm s val valTm)
    (hcall : term.Terms.subst s.t e val = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions ∨ n ∈ valTm.mentions := by
  intro n hn
  obtain ⟨raw, hraw⟩ := DenotesTerm.exists_raw he
  obtain ⟨rawv, hrawv⟩ := DenotesTerm.exists_raw hv
  obtain ⟨-, -, -, hres⟩ := Layered.Terms.terms_subst_ok ht.store hraw hrawv hcall
  obtain ⟨h, hh, hhn⟩ :=
    RawTermDenotes.mentions_subset (s := { s with t := t' }) hres hout n hn
  rcases RawTerm.substOne_nameHandles h hh with hh | hh
  · left
    obtain ⟨m, hm, hmn⟩ := RawTermDenotes.nameHandles_mem hraw he h hh
    rw [DenotesName.functional hmn hhn] at hm
    exact hm
  · right
    obtain ⟨m, hm, hmn⟩ := RawTermDenotes.nameHandles_mem hrawv hv h hh
    rw [DenotesName.functional hmn hhn] at hm
    exact hm


/-- §2.9 item 3d (`term.Terms.instantiate_levels` kernel footprint): universe-level instantiation
does not alter constant names. -/
theorem instantiate_levels_footprint {s : parse.Input} {t' : term.Terms}
    {e out : U32} {ps us : Slice U32} {tm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm)
    (hcall : term.Terms.instantiate_levels s.t e ps us = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions := by
  sorry

/-- §2.9 item 3e (`term.Terms.abstract_free` kernel footprint): abstracting a free variable does
not introduce any constant name. -/
theorem abstract_free_footprint {s : parse.Input} {t' : term.Terms}
    {e var depth out : U32} {tm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm)
    (hcall : term.Terms.abstract_free s.t e var depth = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions := by
  intro n hn
  obtain ⟨raw, hraw⟩ := DenotesTerm.exists_raw he
  obtain ⟨-, -, -, hres⟩ := Layered.Terms.abstract_free_ok ht.store hcall
  obtain ⟨h, hh, hhn⟩ :=
    RawTermDenotes.mentions_subset (s := { s with t := t' }) (hres raw hraw) hout n hn
  rw [RawTerm.close_nameHandles var] at hh
  obtain ⟨m, hm, hmn⟩ := RawTermDenotes.nameHandles_mem hraw he h hh
  rw [DenotesName.functional hmn hhn] at hm
  exact hm


/-- §2.9 item 3f (`term.Terms.abstract_range` kernel footprint): abstracting a free-variable range
does not introduce any constant name. -/
theorem abstract_range_footprint {s : parse.Input} {t' : term.Terms}
    {e lo hi out : U32} {tm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm)
    (hcall : term.Terms.abstract_range s.t e lo hi = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions := by
  intro n hn
  obtain ⟨raw, hraw⟩ := DenotesTerm.exists_raw he
  obtain ⟨-, -, -, -, hres⟩ := Layered.Terms.abstract_range_ok ht.store hcall
  obtain ⟨h, hh, hhn⟩ :=
    RawTermDenotes.mentions_subset (s := { s with t := t' }) (hres raw hraw) hout n hn
  obtain ⟨m, hm, hmn⟩ := RawTermDenotes.nameHandles_mem hraw he h
    (RawTerm.absRange_nameHandles lo.val (hi.val + 1) raw 0 h hh)
  rw [DenotesName.functional hmn hhn] at hm
  exact hm


/-- §2.9 item 5a (`inductive.generate_inner` kernel footprint, works both on the flat path and
inside `with_saved_decls` without `Unleased`): recursors generated for a block mention only names
in `ConeReachable` (block heads, private auxiliary heads when running on an expanded block,
`d.mentions`, `sp`, or `Model.cone`), and `StoreConeClosed` is preserved on `checks'`. -/
theorem generate_inner_cone_reachable {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {recs : alloc.vec.Vec env.Decl} {rec refl : Bool} {res : U32} {idx : alloc.vec.Vec U32}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (ht : TermsPhysOK s.t) (htn : TermNamesIn s.t s.env.names)
    (hrows : EnvRows s.env rows) (hen : EnvNamesIn rows (arenaLen s.env.names))
    (heh : EnvHandlesIn s.t rows) (hkeys : NameKeysOK s.env)
    (hctxNames : ContextNamesIn s.context s.env.names)
    (hctxDead : s.context.live = false)
    (hctxCone : ContextConeClosed s before d sp blockHeads privHeads s.context)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hstoreCone : StoreConeClosed s before d sp blockHeads privHeads checks)
    (hrowsCone : RowsConeClosed s rows before d sp blockHeads privHeads)
    (hsp : ∀ n nm, DenotesName s n nm →
      (∃ r, rows n = some r ∧ nm ∈ Model.spelledNames) →
      nm ∈ sp ∨ nm ∈ blockHeads ∨ nm ∈ privHeads)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hindsReach : ∀ ind ∈ inds.val,
      (∃ nm, DenotesName s ind.d.«name» nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
      (∀ tm, DenotesTerm s ind.d.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n))
    (hctorsReach : ∀ c ∈ ctors.val,
      (∃ nm, DenotesName s c.d.«name» nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
      (∀ tm, DenotesTerm s c.d.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n))
    (hrecnReach : ∀ n ∈ recnames.val,
      ∃ nm, DenotesName s n nm ∧ ConeReachable before d sp blockHeads privHeads nm)
    (hcall : inductive.generate_inner s checks inds ctors recnames =
      .ok (.Ok (recs, rec, refl, res, idx), s', checks')) :
    StoreConeClosed s' before d sp blockHeads privHeads checks' ∧
    ∀ rd ∈ recs.val,
      (∀ tm, DenotesTerm s' rd.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        (∃ nm, DenotesName s' ind nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
        ∀ rl ∈ rules.val,
          (∃ nm, DenotesName s' rl.ctor nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
          ∀ tm, DenotesTerm s' rl.rhs tm →
            ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n) := by
  sorry

/-- §2.9 item 5b (`inductive.Nested.restore_recursors` kernel footprint): restoring auxiliary
recursors replaces every private auxiliary head via `nst.mapping`, `nst.ctor_mapping`, and `recmap`
with `ConeReachable` (with `privHeads = []`) targets and introduces no constant outside
`ConeReachable`. -/
theorem restore_recursors_cone_reachable {nst : inductive.Nested} {s s' : parse.Input}
    {generated restored : alloc.vec.Vec env.Decl}
    {recmap : Slice (U32 × U32)}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (ht : TermsPhysOK s.t) (htn : TermNamesIn s.t s.env.names) (hkeys : NameKeysOK s.env)
    (hnst : NestedWF nst s)
    (hmapReach : ∀ p ∈ nst.mapping.val,
      ∀ tm, DenotesTerm s p.2 tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads List.nil n)
    (hctorMapReach : ∀ p ∈ nst.ctor_mapping.val,
      ∃ nm, DenotesName s p.2.1 nm ∧ ConeReachable before d sp blockHeads List.nil nm)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names ∧
      ∃ nm, DenotesName s p.2 nm ∧ ConeReachable before d sp blockHeads List.nil nm)
    (hprivCovered : ∀ nm ∈ privHeads,
      (∃ p ∈ nst.mapping.val, DenotesName s p.1 nm) ∨
      (∃ p ∈ nst.ctor_mapping.val, DenotesName s p.1 nm) ∨
      (∃ p ∈ recmap.val, DenotesName s p.1 nm))
    (hgen : ∀ rd ∈ generated.val,
      DeclHandlesIn s.t rd ∧ DeclNamesIn (arenaLen s.env.names) rd ∧
      (∀ tm, DenotesTerm s rd.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        (∃ nm, DenotesName s ind nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
        ∀ rl ∈ rules.val,
          (∃ nm, DenotesName s rl.ctor nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
          ∀ tm, DenotesTerm s rl.rhs tm →
            ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n))
    (hcall : inductive.Nested.restore_recursors nst s generated recmap = .ok (.Ok restored, s')) :
    ∀ rd ∈ restored.val,
      (∀ tm, DenotesTerm s' rd.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads List.nil n) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        (∃ nm, DenotesName s' ind nm ∧ ConeReachable before d sp blockHeads List.nil nm) ∧
        ∀ rl ∈ rules.val,
          (∃ nm, DenotesName s' rl.ctor nm ∧ ConeReachable before d sp blockHeads List.nil nm) ∧
          ∀ tm, DenotesTerm s' rl.rhs tm →
            ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads List.nil n) := by
  sorry

/-- §2.9 item 5 (set-level glue): recursor rows whose `refs` stay in `ConeReachable` (with empty
`privHeads`) satisfy `Model.RefsInCone`. -/
theorem generate_restore_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hreach : ∀ r ∈ rs, ∀ n ∈ r.refs,
      ConeReachable before d sp (rs.map (·.name)) List.nil n) :
    Model.RefsInCone sp before d rs := by
  intro r hr n hn
  rcases hreach r hr n hn with hb | hp | hm | hsp | hcone
  · exact Or.inl hb
  · cases hp
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (Or.inl hsp))
  · exact Or.inr (Or.inr (Or.inr hcone))

/-- §2.9 item 1 (`inductive.dependencies.check`, `inductive/dependencies.rs:220-310`): refuses
unless every constant name mentioned by `rd.ty` and every `rl.rhs` of every generated recursor
`rd ∈ recs` is a native/literal result name from `known` (in `sp`), a recursor name in `recs`, a
former or constructor name in `inds`/`ctors`, or reachable along `Row.refs` from `inds`/`ctors`
in `Model.cone`. -/
theorem inductive_dependencies_check_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {known : nbe.Known} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recs : Slice env.Decl} {b : Model.BlockDecl} {sp blockHeads : List Model.Name}
    (hp : RepPhysFailed s rows) (hinv : Model.Inv k)
    (hdisj : ∀ r ∈ Model.logical k.entries, r.name ∉ blockHeads)
    (hrows : ∀ n raw, rows n = some raw →
      (∃ r ∈ Model.logical k.entries, DenotesRow s raw r) ∨
      (∃ ind ∈ inds.val, ind.d.«name» = n ∧ raw.ty = ind.d.ty ∧
        (raw.kind = .Axiom ∨
          ∃ ps ix cs rec refl nr all n1 n2, raw.kind = .Inductive ps ix cs rec refl nr all n1 n2 ∧
            cs.val = ind.ctors.val ∧ all.val = ind.all.val)) ∨
      (∃ c ∈ ctors.val, c.d.«name» = n ∧ raw.ty = c.d.ty ∧
        (raw.kind = .Axiom ∨ ∃ np nf, raw.kind = .Constructor c.induct np nf)))
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hheads : (∀ ind ∈ inds.val,
        (∃ nm, DenotesName s ind.d.«name» nm ∧ nm ∈ blockHeads) ∧
        (∀ h ∈ ind.ctors.val, ∃ c ∈ ctors.val, c.d.«name» = h) ∧
        (∀ h ∈ ind.all.val, ∃ ind' ∈ inds.val, ind'.d.«name» = h)) ∧
      (∀ c ∈ ctors.val,
        (∃ nm, DenotesName s c.d.«name» nm ∧ nm ∈ blockHeads) ∧
        (∃ ind ∈ inds.val, ind.d.«name» = c.induct)) ∧
      (∀ rd ∈ recs.val, ∃ nm, DenotesName s rd.«name» nm ∧ nm ∈ blockHeads))
    (hknown : ∀ opt ∈ ([known.nat, known.nat_zero, known.nat_succ, known.bool_true,
        known.bool_false, known.string_of_list, known.list_nil, known.char_,
        known.list_cons, known.char_of_nat] : List (Option U32)),
      ∀ h, opt = some h → ∃ nm, DenotesName s h nm ∧ (nm ∈ sp ∨ nm ∈ blockHeads))
    (hsp : ∀ n nm, DenotesName s n nm →
      (∃ r, rows n = some r ∧ nm ∈ Model.spelledNames) → nm ∈ sp ∨ nm ∈ blockHeads)
    (hquotPrereq : ∀ n qk raw, rows n = some raw → raw.kind = .Quot qk →
      (∀ pre h, strToUTF8? pre = some "Eq" →
        quotient.prerequisite_of s pre = .ok (some h) →
        ∃ nm, DenotesName s h nm ∧
          ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm) ∧
      (qk = "lift" ∨ qk = "ind" →
        ∀ pre h, strToUTF8? pre = some "Quot.mk" →
          quotient.prerequisite_of s pre = .ok (some h) →
          ∃ nm, DenotesName s h nm ∧
            ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm))
    (hblockMentions : (∀ ind ∈ inds.val, ∀ tm, DenotesTerm s ind.d.ty tm →
        ∀ nm ∈ tm.mentions, nm ∈ (Model.Decl.inductive b.params b.types).mentions) ∧
      (∀ c ∈ ctors.val, ∀ tm, DenotesTerm s c.d.ty tm →
        ∀ nm ∈ tm.mentions, nm ∈ (Model.Decl.inductive b.params b.types).mentions))
    (hcall : inductive.dependencies.check s known inds ctors recs = .ok (.Ok ())) :
    ∀ rd ∈ recs.val,
      (∀ tm, DenotesTerm s rd.ty tm →
        ∀ nm ∈ tm.mentions,
          ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        ∀ rl ∈ rules.val, ∀ tm, DenotesTerm s rl.rhs tm →
          ∀ nm ∈ tm.mentions,
            ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm) := by
  sorry

/-- §2.9 full theorem: chains `inductive_dependencies_check_sound`, `core_preserves_storeConeClosed`,
`quote_preserves_coneReachable`, `checker_whnf_cone_reachable`, `checker_infer_cone_reachable`,
`expose_head_footprint`, `unannotated_footprint`, `subst_footprint`, `instantiate_levels_footprint`,
`abstract_free_footprint`, `abstract_range_footprint`, `generate_inner_cone_reachable`,
`restore_recursors_cone_reachable`, `nested_container_cone_reachable`, and
`generate_restore_cone_reachable` to establish `Model.RefsInCone sp k.entries d rs` for a safe
inductive block accepted by `checkBlockReply`.

Its `hchecks : Model.Checks sp k.entries (.inductive b.params b.types) rs` hypothesis is supplied
from the same `checkBlockReply` run by the safe-block simulation theorem (assembled once 1c's
`BlockRows` lands on this branch), and together with `add_typed_refs_in_cone` discharges
`inductive_add_typed_body_ok` in `Layered/Stateful/Declare.lean`. -/
theorem add_typed_refs_in_cone {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s'))
    (hrows : Model.RowsOf k.entries (.inductive b.params b.types) rs)
    (hsp : ∀ nm, nm ∈ Model.spelledNames →
      (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp)
    (hchecks : Model.Checks sp k.entries (.inductive b.params b.types) rs) :
    Model.RefsInCone sp k.entries (.inductive b.params b.types) rs := by
  sorry

/-! ### §3 Top of the 11-function `save_decls` body-level chain (`add_typed` → `declare_inner` → `declare`)

Single body-level formulation of the entire `save_decls` chain (`host-interface.md:225`):
1. `saveDeclsReply` (`env.Environment.save_decls`)
2. `withSavedDeclsGenAuxReply` (`parse.Input.with_saved_decls0Tuple...`)
3. `generateNestedReply` (`inductive.generate_nested`)
4. `checkBlockWithStoreReply` (`inductive.check_block_with_store`)
5. `checkBlockReply` (`inductive.check_block`)
6. `addTypedLoop0Reply` (`inductive.add_typed_loop0`)
7. `addTypedReply` (`inductive.add_typed`)
8. `declareInnerReply` (`declaration.Input.declare_inner`)
9. `declareClosure1Reply` (`declaration.Input.declare.closure_1::call_once`)
10. `declareAndThenReply` (`core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1`)
11. `declareReply` (`declaration.Input.declare`)

Every definition is a verbatim transcription of `Kernel/Funs.lean` with only the single chain
callee replaced, so every `*_eq_deviceReply` extraction pin holds unconditionally by unfolding.
This is the single body-level chain for M3/M5: `save_decls_reply_spec` and the `Twin` body lemmas
handle the `save_decls` borrow directly as a `PureSite.arcGetMut` read site over `PureHost`.
-/

/-- Verbatim body-level extraction of `inductive.add_typed_loop0` (`Funs.lean:84375-84446`) with
only `inductive.check_block` replaced by `checkBlockReply reply`. -/
def addTypedLoop0Reply (reply : env.Environment → DeclMapReply)
    (iter : alloc.vec.into_iter.IntoIter declaration.Inductive)
    (input : parse.Input) (i : Std.U32) (names : alloc.vec.Vec Std.U32)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref inds
    let (r, input1) ← inductive.block_header input s
    match r with
    | core.result.Result.Ok val =>
      let s1 := alloc.vec.Vec.deref inds
      let r1 ← inductive.ordered_ctors s1 ctors
      match r1 with
      | core.result.Result.Ok val1 =>
        checkBlockReply reply input1 inds val1 val
          inductive.BlockRecords.Generated
      | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input1)
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input1)
  | some i1 =>
    let s := alloc.vec.Vec.deref i1.constructors
    let i2 ← core.slice.Slice.iter s
    let m ←
      core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorSliceIter declaration.Constructor)
        inductive.add_typed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ConstructorU32
        i2 ()
    let ctor_names ←
      core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter declaration.Constructor)
        inductive.add_typed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ConstructorU32)
        (core.iter.traits.collect.FromIteratorVec Std.U32) m
    let r ←
      declaration.Signature.into_decl i1.signature input env.Kind.Axiom
        i1.unsafe_ false
    match r with
    | core.result.Result.Ok val =>
      let i3 ← lift (UScalar.cast .Usize i)
      let i4 ← lift (UScalar.cast .Usize i1.indices)
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 names
      let inds1 ←
        alloc.vec.Vec.push inds
          ({
             d := val,
             params := i3,
             indices := i4,
             ctors := ctor_names,
             nested := 0#usize,
             recursive := false,
             reflexive := false,
             all := v
           } : inductive.Ind)
      let ii ← alloc.vec.IntoIteratorVec.into_iter i1.constructors
      let iter2 ←
        core.iter.traits.iterator.Iterator.enumerate.trait_default
          (core.iter.traits.iterator.IteratorVecIntoIter
          declaration.Constructor) ii
      let s1 : _root_.Sum (alloc.vec.Vec inductive.Ctor) (core.result.Result
        Unit (error_ast.Error error.Diagnostic)) ←
        inductive.add_typed_loop0_loop0 iter2 input i names inds1 ctors iter1
          i1.indices i1.unsafe_ i1.signature.name
      match s1 with
      | Sum.inl v1 => addTypedLoop0Reply reply iter1 input i names inds1 v1
      | Sum.inr r1 => Result.ok (r1, input)
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input)
partial_fixpoint

/-- Verbatim body-level extraction of `inductive.add_typed` (`Funs.lean:84448-84468`) with only
`inductive.add_typed_loop0` replaced by `addTypedLoop0Reply reply`. -/
def addTypedReply (reply : env.Environment → DeclMapReply)
    (input : parse.Input) (block : declaration.InductiveBlock) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let s := alloc.vec.Vec.deref block.types
  let i ← core.slice.Slice.iter s
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter declaration.Inductive)
      inductive.add_typed.closure.Insts.CoreOpsFunctionFnMutTupleShared0InductiveU32
      i ()
  let names ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter declaration.Inductive)
      inductive.add_typed.closure.Insts.CoreOpsFunctionFnMutTupleShared0InductiveU32)
      (core.iter.traits.collect.FromIteratorVec Std.U32) m
  let iter ← alloc.vec.IntoIteratorVec.into_iter block.types
  addTypedLoop0Reply reply iter input block.params names (alloc.vec.Vec.new
    inductive.Ind) (alloc.vec.Vec.new inductive.Ctor)

/-- Extraction pin: at `deviceReply`, `addTypedLoop0Reply` equals `inductive.add_typed_loop0`. -/
theorem add_typed_loop0_eq_deviceReply
    (iter : alloc.vec.into_iter.IntoIter declaration.Inductive)
    (input : parse.Input) (i : Std.U32) (names : alloc.vec.Vec Std.U32)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) :
    addTypedLoop0Reply deviceReply iter input i names inds ctors =
      inductive.add_typed_loop0 iter input i names inds ctors := by
  sorry

/-- Extraction pin: at `deviceReply`, `addTypedReply` equals `inductive.add_typed`. -/
theorem inductive_add_typed_eq_deviceReply
    (input : parse.Input) (block : declaration.InductiveBlock) :
    addTypedReply deviceReply input block = inductive.add_typed input block := by
  sorry

/-! ### Clauses of the accepted block stages (m3-inductive §2.2, §2.4–2.5) -/

section BlockStages

open Model
open Leap.SessionTheory (SessionHead DExpr ContainerAt ReplaceQueueAt sessionLitSupport
  FormerEv CtorEv PubCtorEv EntryEv SupportEv SupportTyped Qualifies teleTake teleAt closedTele
  supportField supportThin)
open Metalean

/-- All stage equations use the cached context returned by the extracted getter. -/
private theorem blockStage_context (s : parse.Input) :
    parse.views.Input.context s = .ok s.context := rfl

/-- The expanded roots established by discovery (N1), or read directly from the submitted block
on the flat route (S1). The natural indices are family-major on either route. -/
structure BlockExpandedRoots (b : BlockDecl) (reg : Registry) where
  outss : List (List (DExpr SessionHead))
  arity : Nat → Nat
  former : Fin (memberCountT b reg) → OpenTerm
  root : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT outss j.val) → OpenTerm

/-- The opened trees of the positive constructor check (S4). -/
structure BlockOpenedCtors {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg) where
  params : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → List OpenBinderT
  fields : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → List OpenBinderT
  unannotated : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → List OpenTerm
  ret : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → OpenTerm
  exits : (j : Fin (memberCountT b reg)) → (c : Fin (ctorsOfT roots.outss j.val)) →
    Fin (fields j c).length → FieldExitT b.types.length reg.length
  args : (j : Fin (memberCountT b reg)) → (c : Fin (ctorsOfT roots.outss j.val)) →
    Fin (fields j c).length → List OpenBinderT
  tails : (j : Fin (memberCountT b reg)) → (c : Fin (ctorsOfT roots.outss j.val)) →
    Fin (fields j c).length → OpenTerm

/-- The public constructor telescope opened on the submitted block. -/
structure BlockPublicCtors (b : BlockDecl) where
  root : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → Model.Term
  params : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → List OpenBinderT
  fields : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → List OpenBinderT
  ret : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → OpenTerm

/-- The flat and saved-declarations forms of the same accepted stage handoff. -/
private inductive BlockStageMode where
  | outer
  | saved (before entry : parse.Input) (save : env.SavedDecls)

private def BlockStageAt (mode : BlockStageMode) (s : parse.Input) (k : Model.K)
    (g : RepGhost) (ctr : Nat) (ds : List env.Decl) (cur : parse.Input) (checks : nbe.Store) : Prop :=
  match mode with
  | .outer => BlockStageInv s k g ctr ds cur checks
  | .saved before entry save => BlockStageInvDuringSave s before save k g ctr entry ds cur checks

private def blockFormerRows (first : inductive.Ind) (inds : Slice inductive.Ind)
    (names : alloc.vec.Vec U32) (rec : Bool) (res : U32) (idx : alloc.vec.Vec U32) : List env.Decl :=
  (inds.val.zip idx.val).map fun (ind, index) => blockFormerRow first ind names rec res index

private def blockCtorRows (first : inductive.Ind) (ctors : Slice inductive.Ctor) : List env.Decl :=
  ctors.val.map (blockCtorRow first.params)

/-- The host assumptions of §2.5, indexed by the final row list and the spells from S0. -/
private def BlockAtHosts (k : Model.K) (b : BlockDecl) (sp : List Model.Name) (rs : List Model.Row)
    (Evidence : Pred → Renaming → Prop) : Prop :=
  let C := cone sp k.entries (.inductive b.params b.types) rs
  RowRefsClosed C → ∀ (P : Pred) (ν : Renaming), Hosts P ν C → RecStable ν rs →
    (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) → Evidence P ν

private def BlockStageSpells (k : Model.K) (sp : List Model.Name) : Prop :=
  sp ⊆ spelledNames ∧
  ∀ n ∈ spelledNames, (∃ r ∈ logical k.entries, r.name = n) → n ∈ sp

private def BlockStageSafeInputs (cur : parse.Input) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (first : inductive.Ind) : Prop :=
  BlockInputsWF cur inds.val ctors.val ∧ inds.val[0]? = some first ∧
  (∀ i ∈ inds.val, i.d.unsafe_ = false ∧ i.d.«partial» = false) ∧
  (∀ c ∈ ctors.val, c.d.unsafe_ = false ∧ c.d.«partial» = false ∧ c.d.identity = none)

private def BlockStageFresh (g : RepGhost) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : List U32) : Prop :=
  let names := inds.val.map (·.d.name) ++ ctors.val.map (·.d.name) ++ recnames
  names.Nodup ∧ ∀ n ∈ names, g.rows n = none

/-- No expanded former name is present in the row map before S3 installs the formers. -/
private def BlockFormerAbsent (g : RepGhost) (inds : Slice inductive.Ind) : Prop :=
  ∀ i ∈ inds.val, g.rows i.d.name = none

/-- Each private head is in registry scope, and its concrete spelling is the corresponding
expanded former's name. These facts apply to the entire roots, including their outer binders. -/
private def BlockExpandedRootScope {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (cur : parse.Input) (inds : Slice inductive.Ind)
    (priv : Nat → Model.Name) : Prop :=
  (∀ a : Fin reg.length, ∃ i,
    inds.val[b.types.length + a.val]? = some i ∧ DenotesName cur i.d.name (priv a.val) ∧
    priv a.val ∉ b.types.map (·.sig.name)) ∧
  (∀ j a, OpenTerm.mentions [.priv a] (roots.former j) = true → a < reg.length) ∧
  (∀ j c a, OpenTerm.mentions [.priv a] (roots.root j c) = true → a < reg.length)

/-- Literal support consulted by the type checker and by host readings of the root. -/
private def blockRootLiteralHeads : OpenTerm → List Model.Name
  | .natLit k => `Nat :: Model.natLitUsedNames k
  | .strLit s => `String :: Model.strLitUsedNames s
  | .app f a | .lam f a | .pi f a => blockRootLiteralHeads f ++ blockRootLiteralHeads a
  | .letE t v b => blockRootLiteralHeads t ++ blockRootLiteralHeads v ++ blockRootLiteralHeads b
  | .proj _ _ recv => blockRootLiteralHeads recv
  | _ => List.nil

/-- The nonlocal heads in every expanded root are reached from the entry's dependency cone.
A supported literal's predecessor rows enter through the captured spelling list. -/
private def BlockExpandedRootCone {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (k : Model.K) (sp : List Model.Name) (rs : List Model.Row) : Prop :=
  let decl := Model.Decl.inductive b.params b.types
  let rootRefs (root : OpenTerm) :=
    (∀ n ∈ root.allNames, n ∈ b.types.map (·.sig.name) ∨ n ∈ Model.coneReach sp k.entries decl rs) ∧
    (∀ n ∈ blockRootLiteralHeads root, ∀ row ∈ logical k.entries, row.name = n →
      row ∈ Model.cone sp k.entries decl rs)
  (∀ j, rootRefs (roots.former j)) ∧ ∀ j c, rootRefs (roots.root j c) ∧
    ∀ n ∈ (roots.root j c).allNames,
      (∃ i : Fin b.types.length, n ∈ (roots.former (Fin.castAdd reg.length i)).allNames) ∨
      (∃ i ∈ b.types, ∃ c ∈ i.ctors, n ∈ c.sig.type.mentions) ∨
      ∃ row ∈ Model.cone sp k.entries decl rs,
        (row.kind.isFormer = true ∨ ∃ ind np fields, row.kind = .ctor ind np fields) ∧ n ∈ row.type.mentions

/-- The original constructors resolve without any private auxiliary family in the restored environment. -/
private def BlockPublicCtorAuxFree (b : BlockDecl) (reg : Registry) (priv : Nat → Model.Name) : Prop :=
  ∀ i ∈ b.types, ∀ c ∈ i.ctors, ∀ a : Fin reg.length, priv a.val ∉ c.sig.type.mentions

/-- The original syntax of an accepted former does not refer to an expanded former. -/
private def BlockCheckedFormerHeads {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (priv : Nat → Model.Name) : Prop :=
  ∀ j, (∀ a, OpenTerm.mentions [.priv a] (roots.former j) = false) ∧
    ∀ n ∈ (roots.former j).allNames,
      n ∉ b.types.map (·.sig.name) ∧ ∀ a : Fin reg.length, n ≠ priv a.val

private def BlockStageRootsDenote {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg)
    (cur : parse.Input) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (priv : Nat → Model.Name) : Prop :=
  inds.val.length = memberCountT b reg ∧
  (∀ j, ∃ i, inds.val[j.val]? = some i ∧ i.indices.val = roots.arity j.val ∧
    DenotesTerm cur i.d.ty ((roots.former j).close priv) ∧
    ∃ head, memberHeadT b reg j.val = some head ∧ DenotesName cur i.d.name (Model.SessionHead.close priv head)) ∧
  (∀ j : Fin (memberCountT b reg), ∃ i : inductive.Ind, inds.val[j.val]? = some i ∧
    (ctors.val.filter (·.induct == i.d.name)).length = ctorsOfT roots.outss j.val) ∧
  ∀ j c, ∃ i ctor, inds.val[j.val]? = some i ∧
    (ctors.val.filter (·.induct == i.d.name))[c.val]? = some ctor ∧
    DenotesTerm cur ctor.d.ty ((roots.root j c).close priv)

private def BlockPrimaryFormersDenote (cur : parse.Input) (inds : Slice inductive.Ind)
    (b : BlockDecl) : Prop :=
  List.Forall₂ (fun (i : inductive.Ind) (d : Model.IndDecl) =>
    DenotesSig cur i.d d.sig ∧ i.params.val = b.params ∧ i.indices.val = d.indices ∧
    List.Forall₂ (DenotesName cur) i.ctors.val (d.ctors.map (·.sig.name)))
    (inds.val.take b.types.length) b.types

private def BlockPrimaryRecNames (cur : parse.Input) (recnames : Slice U32) (b : BlockDecl) : Prop :=
  recnames.val.length = b.types.length ∧
  ∀ j : Fin b.types.length, ∃ n, recnames.val[j.val]? = some n ∧
    DenotesName cur n (.str (b.types[j]).sig.name "rec")

private def BlockPrimaryRoots {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg) : Prop :=
  ∀ j : Fin b.types.length, roots.former (Fin.castAdd reg.length j) = (b.types[j]).sig.type.toOpen

private def BlockStageLevels (cur : parse.Input) (levels : alloc.vec.Vec U32)
    (ps : List Model.Name) : Prop :=
  List.Forall₂ (DenotesLevel cur) levels.val (ps.map ULevel.param)

private def BlockStageGadgets (cur : parse.Input) (unary binary : List Model.Name) : Prop :=
  ∃ g, inductive.Gadgets.find cur.t cur.env cur.context = .ok g ∧
    List.Forall₂ (DenotesName cur) (g.unary.val.filterMap id) unary ∧
    List.Forall₂ (DenotesName cur) (g.binary.val.filterMap id) binary

private def BlockStageParams (cur : parse.Input) (priv : Nat → Model.Name)
    (params : alloc.vec.Vec U32) (locals : alloc.vec.Vec (U32 × Option U32))
    (P : List OpenBinderT) : Prop :=
  List.Forall₂ (fun id (p : OpenBinderT) =>
    DenotesTerm cur id (.free p.1) ∧
    ∃ ty, locals.val[p.1]? = some (ty, none) ∧ DenotesTerm cur ty (OpenTerm.close priv p.2)) params.val P

/-- At a retained generation the store belongs to the previous checker's ghost in the grown
environment. The world extension transports that checker's local interpretations. -/
private def BlockRetainedChecker (prev : check.Checker) (G : Layered.Nbe.Physical.Ghost)
    (cur : parse.Input) : Prop :=
  (prev.en.s.generation = none ∨ prev.en.s.generation = some cur.context.generation) →
    Layered.Nbe.Physical.StoreInv (engineWorld prev.en) G prev.en.s cur.env ∧
    ∀ kn, nbe.Known.new cur.env cur.context = .ok kn →
      Layered.Nbe.WorldExtends (engineWorld prev.en) (staticWorld cur.t cur.env cur.context kn)

private def BlockSeeds (b : BlockDecl) (seeds : List (List (DExpr SessionHead))) : Prop :=
  List.Forall₂ (fun (i : Model.IndDecl) (ss : List (DExpr SessionHead)) =>
    List.Forall₂ (fun (c : Model.CtorDecl) (seed : DExpr SessionHead) =>
      (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed)
      i.ctors ss) b.types seeds

private def BlockSeedRefs (rows : List Model.Row) (b : BlockDecl)
    (seeds : List (List (DExpr SessionHead))) : Prop :=
  ∀ n ∈ seeds.flatten.flatMap DExpr.constNames, n ∉ b.types.map (·.sig.name) →
    ∃ r ∈ rows, r.name = n ∧ r.unsafeFlag = false ∧ r.partialFlag = false

/-- The primary and expanded role names used by the same host's two family-axiom worlds. -/
private def blockHostNames (b : BlockDecl) (r : Nat) (ν : Renaming) (priv : Nat → Model.Name) :
    Fin (b.types.length + r) → Model.Name :=
  Fin.append (fun j => ν.f (primNamesFn b j)) (fun a => priv a.val)

private def BlockFormerReadings (P : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg)
    (priv : Nat → Model.Name) (result : ULevel) (hps : ps.Nodup)
    (fe : FormerEv P.E ps.length (memberCountT b reg)) : Prop :=
  fe.np = b.params ∧ (∀ j, fe.nidx j = roots.arity j.val) ∧
  (∀ j, CertReads P.E P.ρ ps hps .nil (fun _ => none)
    ((roots.former j).rename ν |>.close priv) (fe.A j)) ∧
  ULevel.Denotes ps result fe.level

/-- The telescope readings for the terms opened by the checker or by the fresh generator.
The caller uses the generator's binders for FormerReadsT. -/
private def BlockFormerBinderReadings (P : Pred) (ν : Renaming) (ps : List Model.Name)
    (hps : ps.Nodup) {p r : Nat} (priv : Nat → Model.Name)
    (fe : FormerEv P.E ps.length (p + r)) (params : List (OpenBinderH GenHead))
    (indices : Fin (p + r) → List (OpenBinderH GenHead)) : Prop :=
  (∃ hP : params.length = fe.np, ∀ i : Fin fe.np, ∃ D u,
    CertReads P.E P.ρ ps hps (LocalTele.ofCtx (teleTake (closedTele fe.params) i i.isLt.le))
      (localMapT ((params.take i.val).map Prod.fst) (0 + i.val))
      (GenTerm.close priv (GenTerm.rename ν (params[i.val]'(by rw [hP]; exact i.isLt)).2)) D ∧
    (P.E[teleTake (closedTele fe.params) i i.isLt.le] ⊢
      D ≡ teleAt (closedTele fe.params) i : .sort u)) ∧
  ∀ j, ∃ hI : (indices j).length = fe.nidx j, ∀ i : Fin (fe.nidx j), ∃ D u,
    CertReads P.E P.ρ ps hps
      (LocalTele.ofCtx (fe.params ++ teleTake (fe.indices j) i i.isLt.le))
      (localMapT (params.map Prod.fst ++ ((indices j).take i.val).map Prod.fst) (fe.np + i.val))
      (GenTerm.close priv (GenTerm.rename ν ((indices j)[i.val]'(by rw [hI]; exact i.isLt)).2)) D ∧
    (P.E[fe.params ++ teleTake (fe.indices j) i i.isLt.le] ⊢
      D ≡ teleAt (fe.indices j) i : .sort u)

private def BlockOpenedCtorsLayout (rows : List Model.Row) (ps unary binary : List Model.Name)
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (params : List OpenBinderT) (trees : BlockOpenedCtors roots) : Prop :=
  (∀ j c, OpenedCtorT unary binary (roots.root j c) params
    (trees.params j c) (trees.fields j c) (trees.unannotated j c) (trees.ret j c)) ∧
  (∀ j c g, FieldWalkAtT rows unary binary b reg (ps.map ULevel.param) params roots.arity
    (((trees.fields j c).take g.val).map Prod.fst)
    (recIdsBeforeT (trees.fields j c) (trees.exits j c) g.val)
    ((trees.fields j c)[g]).2 (trees.args j c g) (trees.tails j c g) (trees.exits j c g)) ∧
  ∀ j c,
    let active := (b.types.map fun t => SessionHead.name t.sig.name) ++
      List.ofFn (fun a : Fin reg.length => SessionHead.priv a.val)
    ∃ hd idx, memberHeadT b reg j.val = some hd ∧
      (trees.ret j c).spine = (.const hd (ps.map ULevel.param), OpenTermH.vars params ++ idx) ∧
      idx.length = roots.arity j.val ∧
      ∀ i ∈ idx, OpenTerm.mentions active i = false ∧
        ∀ y ∈ recIdsBeforeT (trees.fields j c) (trees.exits j c) (trees.fields j c).length,
          i.freeIn y = false

private def BlockPublicCtorsLayout {b : BlockDecl} (params : List OpenBinderT)
    (pub : BlockPublicCtors b) : Prop :=
  (∀ j c, pub.root j c = (b.types[j]).ctors[c].sig.type) ∧
  ∀ j c, (pub.params j c).map Prod.fst = params.map Prod.fst ∧
    (pub.root j c).toOpen =
      OpenTermH.bindRaw false (pub.params j c) (OpenTermH.bindRaw false (pub.fields j c) (pub.ret j c)) ∧
    (b.types[j]).ctors[c].fields = (pub.fields j c).length ∧
    (params.map Prod.fst ++ (pub.fields j c).map Prod.fst).Nodup ∧
    (∀ p ∈ pub.params j c, p.2.ClosedAt 0) ∧
    (∀ f ∈ pub.fields j c, f.2.ClosedAt 0) ∧ (pub.ret j c).ClosedAt 0

private def BlockExpandedReadings (P : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (params : List OpenBinderT) (trees : BlockOpenedCtors roots)
    (priv : Nat → Model.Name) (hps : ps.Nodup)
    (fe : FormerEv P.E ps.length (memberCountT b reg))
    (hi : Function.Injective (blockHostNames b reg.length ν priv))
    (hf : ∀ j, P.ρ.coord (blockHostNames b reg.length ν priv j) = none)
    (ctor : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (trees.fields j c).length) : Prop :=
  let ρexp := axRoles P.ρ fe.A (blockHostNames b reg.length ν priv) hi hf
    (b.types.length + reg.length) (Nat.le_refl _)
  (∀ j c, CertReads fe.expEnv ρexp ps hps .nil (fun _ => none)
    ((roots.root j c).rename ν |>.close priv) (ctor j c).ty) ∧
  (∀ j c (g : Fin (trees.fields j c).length),
     let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
     let xs := params.map Prod.fst ++ ((trees.fields j c).take g.val).map Prod.fst
     let Γ := fe.paramsUp (b.types.length + reg.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le
     CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ) (localMapT xs (fe.np + g.val))
       (OpenTerm.close priv (OpenTerm.rename ν ((trees.fields j c)[g]).2)) ((ctor j c).Φw gc) ∧
     ∃ hu : g.val < (trees.unannotated j c).length,
       CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ) (localMapT xs (fe.np + g.val))
         (OpenTerm.close priv (((trees.unannotated j c)[g.val]'hu).rename ν)) (teleAt (ctor j c).Φ gc)) ∧
  (∀ j c (g : Fin (trees.fields j c).length),
     let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
     let xs := params.map Prod.fst ++ ((trees.fields j c).take g.val).map Prod.fst
     let args := trees.args j c g
     let Γ := fe.paramsUp (b.types.length + reg.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le
     match trees.exits j c g, (ctor j c).exit gc with
     | .ordinary, .ordinary O _ =>
         CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ) (localMapT xs (fe.np + g.val))
           (OpenTerm.close priv (OpenTerm.rename ν (OpenTermH.bindRaw false args (trees.tails j c g)))) O
     | .recursive t idx, .recursive arity Δ t' κ _ _ =>
         args.length = arity ∧
         (match t with | .inl s => s.val | .inr a => b.types.length + a.val) = t'.val ∧
         (∀ (i : Fin arity) (hi : i.val < args.length),
           let Γi := Γ ++ teleTake Δ i.val i.isLt.le
           CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γi)
             (localMapT (xs ++ (args.take i.val).map Prod.fst) (fe.np + g.val + i.val))
             (OpenTerm.close priv (OpenTerm.rename ν (args[i.val]'hi).2)) (teleAt Δ i)) ∧
         (∀ (i : Fin (fe.nidx t')) (hi : i.val < idx.length),
           CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx (Γ ++ Δ))
             (localMapT (xs ++ args.map Prod.fst) (fe.np + g.val + arity))
             (OpenTerm.close priv ((idx[i.val]'hi).rename ν)) (κ i))
     | _, _ => False) ∧
  ∀ j c (i : Fin (fe.nidx j)),
    ∃ hi : i.val < ((trees.ret j c).spine.2.drop b.params).length,
      let Γ := fe.paramsUp (b.types.length + reg.length) ++ (ctor j c).Φ
      CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ)
        (localMapT (params.map Prod.fst ++ (trees.fields j c).map Prod.fst) (fe.np + (ctor j c).nf))
        (OpenTerm.close priv (OpenTerm.rename ν (((trees.ret j c).spine.2.drop b.params)[i.val]'hi))) ((ctor j c).is i)

private def BlockGroupsMatch {rows : List Model.Row} {reg : Registry}
    (nst : inductive.Nested) (gp : GroupPartition rows reg) : Prop :=
  gp.ngroups = nst.groups.val.length ∧
  (∀ a, let g := (gp.groupOf a).val
    ∃ start, nst.groups.val[g]? = some start ∧ start.val ≤ a.val ∧
      a.val < ((nst.groups.val[g + 1]?).map (·.val)).getD reg.length) ∧
  ∀ g, ∃ (start : Usize) (a : Fin reg.length), nst.groups.val[g.val]? = some start ∧
    a.val = start.val ∧ gp.groupOf a = g

private def BlockStageGroupOrder (rows : List Model.Row) {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (nst : inductive.Nested) (order : alloc.vec.Vec Usize) : Prop :=
  ∃ (gp : GroupPartition rows reg) (pos : Fin gp.ngroups → Nat),
    BlockGroupsMatch nst gp ∧
    (∀ g, gp.groupNested g = 0 → ∃ slot, order.val[pos g]? = some slot ∧ slot.val = g.val) ∧
    (∀ g : Fin gp.ngroups, gp.groupNested g = 0 →
      ∀ param ∈ gp.groupParams g,
        match param.spine with
        | (.const (.name sib) _, pfx) =>
            sib ∈ gp.groupSibs g → pfx.length < (gp.groupParams g).length →
            pfx ≠ (gp.groupParams g).take pfx.length
        | _ => True) ∧
    (∀ (a₁ a₂ : Fin reg.length),
      gp.groupNested (gp.groupOf a₁) = 0 → gp.groupNested (gp.groupOf a₂) = 0 →
      gp.groupOf a₁ ≠ gp.groupOf a₂ →
      MentionsPriv roots.outss b.types.length a₁.val a₂.val →
      pos (gp.groupOf a₂) < pos (gp.groupOf a₁))

private def BlockGeneratorInput {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (ps unary binary : List Model.Name) (params : List OpenBinderT) (trees : BlockOpenedCtors roots)
    (genP : List (OpenBinderH GenHead)) (sorts : Fin (memberCountT b reg) → GenSortT (memberCountT b reg)) :
    Prop :=
  let memberHead := fun j => ((memberHeadT b reg j).map Model.SessionHead.toGen).map
    (OpenTermH.const · (ps.map ULevel.param))
  let recHead := fun j => if h : j < b.types.length then some (GenHead.name (.str (b.types[j]).sig.name "rec"))
    else if j - b.types.length < reg.length then some (.privRec (j - b.types.length)) else none
  let ctorHead := fun j c => if h : j < b.types.length then
      ((b.types[j]).ctors[c]?).map (fun d => GenHead.name d.sig.name)
    else if j - b.types.length < reg.length then some (.privCtor (j - b.types.length) c) else none
  (∀ j : Fin (memberCountT b reg),
      some (sorts j).family = (memberHeadT b reg j.val).map Model.SessionHead.toGen ∧
      some (sorts j).recName = recHead j.val ∧
      GenSortOfT (j.val == 0) genP (roots.former j) (sorts j) ∧
      (sorts j).ctors.length = ctorsOfT roots.outss j.val ∧
      ∀ (c : Fin (ctorsOfT roots.outss j.val)) (gc : GenCtorT (memberCountT b reg)),
        (sorts j).ctors[c.val]? = some gc →
        some gc.name = ctorHead j.val c.val ∧
        GenCtorOfT unary binary genP (roots.root j c) memberHead
          (List.ofFn (trees.exits j c))
          (List.ofFn fun g => match trees.exits j c g with
            | .recursive t indices =>
                (memberHead (match t with | .inl s => s.val | .inr a => b.types.length + a.val)).map
                  fun hd =>
                    recShapeT (params.map OpenBinderT.toGen)
                      (((trees.fields j c).take g.val).map OpenBinderT.toGen)
                      ((trees.args j c g).map OpenBinderT.toGen) hd (indices.map OpenTerm.toGen)
            | .ordinary => none)
          j.val gc) ∧
    GenInputWFT genP sorts (fun j => roots.arity j.val) (fun j c g =>
      if hc : c.val < ctorsOfT roots.outss j.val then
        if hg : g.val < (trees.fields j ⟨c.val, hc⟩).length then
          match trees.exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
          | .recursive _ _ => some (trees.args j ⟨c.val, hc⟩ ⟨g.val, hg⟩).length
          | .ordinary => none
        else none
      else none)

private def blockPublicNames (b : BlockDecl) (ν : Renaming) : Fin b.types.length → Model.Name :=
  fun i => ν.f (primNamesFn b i)

private def BlockPublicReadings (host : Pred) (ν : Renaming) (ps unary binary : List Model.Name)
    {b : BlockDecl} {reg : Registry} (pub : BlockPublicCtors b) (hps : ps.Nodup)
    (priv : Nat → Model.Name) (fe : FormerEv host.E ps.length (memberCountT b reg))
    (hi : Function.Injective (blockPublicNames b ν))
    (hf : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
    (pubCtor : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → PubCtorEv fe j) : Prop :=
  let ρpub := axRoles host.ρ (fun j : Fin b.types.length => fe.A (Fin.castAdd reg.length j))
    (blockPublicNames b ν) hi hf b.types.length (Nat.le_refl _)
  (∀ j c, CertReads fe.pubEnv ρpub ps hps .nil (fun _ => none)
    ((pub.root j c).rename ν) (pubCtor j c).ty) ∧
  ∀ j c, ∃ doms, openPiDoms (b.params + (pubCtor j c).nf) (pub.root j c).toOpen = some doms ∧
    ∀ x : Fin (pubCtor j c).nf, ∃ (hx : b.params + x.val < doms.length) (u : OpenTerm),
      UnannotatesT unary binary (doms[b.params + x.val]'hx) u ∧
      let Γ := fe.paramsUp b.types.length ++ teleTake (pubCtor j c).Wu x x.isLt.le
      CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx Γ) (fun _ => none)
        ((u.rename ν).close priv) (teleAt (pubCtor j c).Wu x)

private def BlockEntryReadings (host : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} (hps : ps.Nodup) (priv : Nat → Model.Name)
    (fe : FormerEv host.E ps.length (memberCountT b reg))
    (hi : Function.Injective (blockPublicNames b ν))
    (hf : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
    (entry : (a : Fin reg.length) → EntryEv fe a) : Prop :=
  let ρpub := axRoles host.ρ (fun j : Fin b.types.length => fe.A (Fin.castAdd reg.length j))
    (blockPublicNames b ν) hi hf b.types.length (Nat.le_refl _)
  ∀ a : Fin reg.length,
    let key := reg[a].key
    let us := key.rawLevels.map ULevel.ofRaw
    let args := key.abstractedParams.map OpenTerm.ofDExpr
    host.ρ.coord (ν.f key.containerOcc) = some (.ind (entry a).η (entry a).sort) ∧
    (∃ h : us.length = (entry a).J.nlevels, ∀ i : Fin (entry a).J.nlevels,
      ULevel.Denotes ps (us[i.val]'(by rw [h]; exact i.isLt)) ((entry a).us i)) ∧
    ∃ h : args.length = (entry a).J.nparams, ∀ i : Fin (entry a).J.nparams,
      CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx (fe.paramsUp b.types.length))
        (fun _ => none) ((args[i.val]'(by rw [h]; exact i.isLt)).rename ν |>.close priv) ((entry a).d i)

private def BlockSupportAt (host : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} (hps : ps.Nodup)
    (P : List OpenBinderT) (trees : BlockOpenedCtors roots) (pub : BlockPublicCtors b)
    (priv : Nat → Model.Name) (fe : FormerEv host.E ps.length (memberCountT b reg))
    (hiPub : Function.Injective (blockPublicNames b ν))
    (hfPub : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
    (hiExp : Function.Injective (blockHostNames b reg.length ν priv))
    (hfExp : ∀ j, host.ρ.coord (blockHostNames b reg.length ν priv j) = none)
    (ctor : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → CtorEv fe j)
    (pubCtor : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → PubCtorEv fe j)
    (dims : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val)
    (nf : ∀ j c, (pubCtor j c).nf = (ctor (Fin.castAdd reg.length j) (c.cast (dims j))).nf) : Prop :=
  let ρpub := axRoles host.ρ (fun j : Fin b.types.length => fe.A (Fin.castAdd reg.length j))
    (blockPublicNames b ν) hiPub hfPub b.types.length (Nat.le_refl _)
  let ρexp := axRoles host.ρ fe.A (blockHostNames b reg.length ν priv) hiExp hfExp
    (b.types.length + reg.length) (Nat.le_refl _)
  ∀ j c, Qualifies fe (fun j => (b.types[j]).ctors.length) j →
    let jExp := Fin.castAdd reg.length j
    let cExp := c.cast (dims j)
    let L := fun (x : Fin (ctor jExp cExp).nf) => supportFinsT (pub.fields j c) x.val
    ∃ (support : ∀ x, SupportEv fe (ctor jExp cExp) (pubCtor j c) (nf j c) L x)
      (inc : ∀ (x : Fin (ctor jExp cExp).nf) (i : Fin (L x).length),
        Fin (fe.np + (L (supportField fe x ((L x).get i))).length) → Fin (fe.np + i)),
      (∀ x i v, (supportThin (np := fe.np) (L x) i.val i.isLt.le (inc x i v)).val =
        (supportThin (np := fe.np) (L (supportField fe x ((L x).get i))) _ (Nat.le_refl _) v).val) ∧
      (∀ x, Nonempty (SupportTyped fe support inc x)) ∧
      ∀ x,
        let expIds := (L x).filterMap fun i => ((trees.fields jExp cExp)[i.val]?).map Prod.fst
        let pubIds := (L x).filterMap fun i => ((pub.fields j c)[i.val]?).map Prod.fst
        (∃ id dom, (trees.fields jExp cExp)[x.val]? = some (id, dom) ∧
          let Γ := fe.paramsUp (b.types.length + reg.length) ++ Leap.SessionTheory.supportTele fe support inc x
          CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ)
            (localMapT (P.map Prod.fst ++ expIds) (fe.np + (L x).length))
            ((OpenTerm.rename ν dom).close priv) (support x).dom) ∧
        ∃ id dom, (pub.fields j c)[x.val]? = some (id, dom) ∧
          let Γ := fe.paramsUp b.types.length ++ Leap.SessionTheory.supportTeleW fe support inc x
          CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx Γ)
            (localMapT (P.map Prod.fst ++ pubIds) (fe.np + (L x).length))
            ((OpenTerm.rename ν dom).close priv) (support x).domW

/-- The expression `check_ctor` stores for a recursive field (`Checker.bind` over the opened parameters, the earlier
fields and the field's arguments, `inductive.rs:1583-1587`): `n` leading `Π`s over a spine headed by the constant
`family`, which `minor_premises` reopens by telescope and reads with `ind_app` (`:1797-1814`). -/
private def RecShapeTarget (sc : scope_backend.Storage) (target : U32) (n : Nat) (family : U32) : Prop :=
  ∃ body hd args ls, PeelsPis sc n target body ∧ SpineOf sc body hd args ∧ termCell sc hd.val = some (.Const family ls)

/-- S4's recursive-field receipts: each constructor's slot in its family and field count, and for each recursive
field the stored handle (`check_ctor`'s `Checker.bind`, `inductive.rs:1583-1587`) with its argument count, its
binder count and head (`RecShapeTarget`), and its denotation: the `recShapeT` over the parameters, the earlier fields
at their unannotated domains (`check_ctor` binds the local of `unannotated(ck, a)`, `trees.unannotated`), the field's own
arguments, the family's head at the block's universes and the exit's indices. S6 relates it to `BlockGeneratorInput`'s
shape over the written domains: opening the shared prefix erases the earlier fields' annotations. -/
private def BlockCtorShapes {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (cur : parse.Input) (ps : List Model.Name) (P : List OpenBinderT) (priv : Nat → Model.Name)
    (trees : BlockOpenedCtors roots) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) : Prop :=
  ∀ j c, ∃ (ind : inductive.Ind) (ctor : inductive.Ctor) (pos : Nat)
      (shape : alloc.vec.Vec (Option (U32 × Usize))),
    inds.val[j.val]? = some ind ∧ ctors.val[pos]? = some ctor ∧ ctor.induct = ind.d.name ∧
    ctor.index.val = c.val ∧ ctor.fields.val = (trees.fields j c).length ∧ shapes.val[pos]? = some shape ∧
    List.Forall₂ (fun actual (x : Fin (trees.fields j c).length) =>
      match trees.exits j c x with
      | .ordinary => actual = none
      | .recursive tgt indices =>
        let t := match tgt with | .inl j => j.val | .inr a => b.types.length + a.val
        ∃ (target : U32) (args : Usize), actual = some (target, args) ∧
          args.val = (trees.args j c x).length ∧
          (∃ (i : inductive.Ind), inds.val[t]? = some i ∧
            RecShapeTarget cur.t.scope target (b.params + x.val + args.val) i.d.name) ∧
          ∃ (hd : SessionHead) (tm : Model.Term), memberHeadT b reg t = some hd ∧
            GenTerm.toTerm? ((recShapeT (P.map OpenBinderT.toGen)
              (((((trees.fields j c).take x.val).map Prod.fst).zip ((trees.unannotated j c).take x.val)).map
                OpenBinderT.toGen)
              ((trees.args j c x).map OpenBinderT.toGen)
              (OpenTermH.const (Model.SessionHead.toGen hd) (ps.map ULevel.param))
              (indices.map OpenTerm.toGen)).mapHead (GenHead.name ∘ GenHead.close priv)) = some tm ∧
            DenotesTerm cur target tm)
      shape.val (List.finRange (trees.fields j c).length)

/-- `BlockCtorShapes` reads only occupied term and name cells, which arena growth keeps (term denotation is
monotone). -/
private theorem BlockCtorShapes.mono {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {a z : parse.Input} {ps : List Model.Name} {P : List OpenBinderT} {priv : Nat → Model.Name}
    {trees : BlockOpenedCtors roots} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    (hx : ArenasExtend a z) (h : BlockCtorShapes a ps P priv trees inds ctors shapes) :
    BlockCtorShapes z ps P priv trees inds ctors shapes := by
  have cells : TermCellsExtend a.t z.t := hx.2.2.1
  have peel : ∀ {count target body}, PeelsPis a.t.scope count target body →
      PeelsPis z.t.scope count target body := by
    intro count target body hpeel
    induction hpeel with
    | zero => exact .zero
    | succ hcell _ ih => exact .succ (cells.node hcell) ih
  have spineAtConst : ∀ {root head args family levels}, SpineOf a.t.scope root head args →
      termCell a.t.scope head.val = some (.Const family levels) → SpineOf z.t.scope root head args := by
    intro root head args family levels hspine
    induction hspine with
    | head =>
      intro hhead
      exact .head fun a b happ => by rw [cells.node hhead] at happ; cases happ
    | app hcell _ ih =>
      intro hhead
      exact .app (cells.node hcell) (ih hhead)
  intro j c
  obtain ⟨ind, ctor, pos, shape, hi, hc, hparent, hslot, hfields, hget, hshape⟩ := h j c
  refine ⟨ind, ctor, pos, shape, hi, hc, hparent, hslot, hfields, hget, hshape.imp ?_⟩
  intro actual x hread
  cases hexit : trees.exits j c x with
  | ordinary => simpa only [hexit] using hread
  | recursive =>
    rw [hexit] at hread
    obtain ⟨target, args, hactual, hargs,
      ⟨family, hfamily, body, head, spine, levels, hpeel, hspine, hhead⟩,
      hd, tm, hmember, hterm, hdenotes⟩ := hread
    exact ⟨target, args, hactual, hargs,
      ⟨family, hfamily, body, head, spine, levels,
        peel hpeel, spineAtConst hspine hhead, cells.node hhead⟩,
      hd, tm, hmember, hterm, hdenotes.mono hx⟩

private def BlockCtorFieldCounts {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (trees : BlockOpenedCtors roots) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) : Prop :=
  ∀ c ∈ ctors.val, ∃ (j : Fin (memberCountT b reg)) (slot : Fin (ctorsOfT roots.outss j.val))
    (i : inductive.Ind), inds.val[j.val]? = some i ∧
      (ctors.val.filter (·.induct == i.d.name))[slot.val]? = some c ∧
      c.fields.val = (trees.fields j slot).length

private def BlockFlatCtorInputs (cur : parse.Input) {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) : Prop :=
  ∀ j : Fin b.types.length,
    (b.types[j]).ctors.length = ctorsOfT roots.outss j.val ∧
    ∀ c : Fin (b.types[j]).ctors.length, ∃ (i : inductive.Ind) (raw : inductive.Ctor),
      inds.val[j.val]? = some i ∧ (ctors.val.filter (·.induct == i.d.name))[c.val]? = some raw ∧
      DenotesSig cur raw.d (b.types[j]).ctors[c].sig ∧
      raw.fields.val = (b.types[j]).ctors[c].fields ∧ raw.params.val = b.params ∧ raw.index.val = c.val

/-- m3-inductive §2.2 S2. The checker returns its parameter handles and its actual locals
for S4, together with the generation selected by `stage_store`. The telescope readings use
the locals of this check, in the predecessor world. Normalize the extracted context reads
in the checker stages with `blockStage_context`. -/
private theorem block_stage_formers {mode : BlockStageMode} {s cur : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {checks store spare : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} {priv : Nat → Model.Name}
    {ps unary binary sp : List Model.Name} {rs : List Model.Row} {paramLevels idx params : alloc.vec.Vec U32}
    {t : term.Terms} {ck ck' : check.Checker} {res : U32}
    {Q : Prop} (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr List.nil cur checks) (hinv : Model.Inv k)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hentryRows : RepRows s k g) (habsent : BlockFormerAbsent g inds)
    (hclosed : ∀ i ∈ inds.val, TermClosed cur.t i.d.ty)
    (hprimary : BlockPrimaryFormersDenote cur inds b)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (hprimaryRoots : BlockPrimaryRoots roots)
    (hrootScope : reg ≠ List.nil → BlockExpandedRootScope roots cur inds priv)
    (hrootCone : Q → reg ≠ List.nil → BlockExpandedRootCone roots k sp rs)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hparams : first.params.val = b.params ∧ List.Forall₂ (DenotesName cur) first.d.params.val ps)
    (hps : ps.Nodup)
    (hlevels : term.Terms.param_levels cur.t (alloc.vec.Vec.deref first.d.params) = .ok (paramLevels, t))
    (hstore : parse.Input.stage_store { cur with t } checks cur.context = .ok (store, spare))
    (hstart : check.Checker.with_safety t cur.env cur.context store first.d.params false = .ok ck)
    (hrun : inductive.check_formers_and_domains ck inds ctors first.params (alloc.vec.Vec.new U32) =
      .ok (.Ok (res, idx), ck', params)) :
    BlockStageAt mode s k g ctr List.nil { cur with t := ck'.en.t } ck'.en.s ∧
    LocalsIn ck'.en.locals ck'.en.t.scope ∧
    ck'.en.env = cur.env ∧ ck'.en.context = cur.context ∧
    ck'.en.s.generation = some cur.context.generation ∧
    BlockStageLevels { cur with t := ck'.en.t } paramLevels ps ∧
    BlockStageGadgets { cur with t := ck'.en.t } unary binary ∧
    BlockCheckedFormerHeads roots priv ∧
    res.val < arenaLen ck'.en.t.u.levels ∧ (∀ lv ∈ idx.val, lv.val < arenaLen ck'.en.t.u.levels) ∧
    (∃ (G : Layered.Nbe.Physical.Ghost) (Δ : Layered.Nbe.Ctx),
      Layered.Nbe.Physical.Inv (engineWorld ck'.en) G Δ ck'.en) ∧
    ∃ (result : ULevel) (indexLevels : List ULevel) (P : List OpenBinderT)
      (indices : Fin (memberCountT b reg) → List OpenBinderT),
      DenotesLevel { cur with t := ck'.en.t } res result ∧
      List.Forall₂ (DenotesLevel { cur with t := ck'.en.t }) (idx.val.take b.types.length) indexLevels ∧
      indexLevels.length = b.types.length ∧ idx.val.length = inds.val.length ∧
      (∀ j : Fin b.types.length,
        roots.arity j.val = (b.types[j]).indices ∧
        roots.former (Fin.castAdd reg.length j) = (b.types[j]).sig.type.toOpen) ∧
      P.length = b.params ∧ (P.map Prod.fst).Pairwise (· < ·) ∧
      BlockStageParams { cur with t := ck'.en.t } priv params ck'.en.locals P ∧
      (∀ j, ∃ (ps' : List OpenBinderT) (l : ULevel),
        ps'.map Prod.fst = P.map Prod.fst ∧
        FormerOpensT (roots.former j) (ps' ++ indices j) (.sort l)) ∧
      (Q → BlockAtHosts k b sp rs (fun host ν => ∀ privHost, ∃ fe,
        BlockFormerReadings host ν ps roots privHost result hps fe ∧
        BlockFormerBinderReadings host ν ps hps privHost fe (P.map OpenBinderT.toGen)
          (fun j => (indices j).map OpenBinderT.toGen))) := by
  sorry

/-- m3-inductive §2.2 S3. Only the former rows are installed. S4 consumes the recursive scan
and closes the ordinary-exit part of the nonrecursive clause. The checker store keeps its tag
from S2. A spelling insertion advances the generation past that tag, and an insertion at the
same generation transports the store with `StoreInv.env_grow`. Successful insertion proves
freshness in both the unique-Arc and held or journaled declaration-map branches. -/
private theorem block_stage_declare_formers {mode : BlockStageMode}
    {s cur cur' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {prev : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {names idx levels : alloc.vec.Vec U32} {res : U32} {recursive : Bool}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} {priv : Nat → Model.Name}
    {G : Layered.Nbe.Physical.Ghost} {Δ : Layered.Nbe.Ctx} {ps unary binary : List Model.Name}
    (hmid : BlockStageAt mode s k g ctr List.nil cur prev.en.s)
    (htag : prev.en.s.generation = some cur.context.generation)
    (hprev : Layered.Nbe.Physical.Inv (engineWorld prev.en) G Δ prev.en)
    (hchecker : prev.en.t = cur.t ∧ prev.en.env = cur.env ∧ prev.en.context = cur.context)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hclosed : ∀ i ∈ inds.val, TermClosed cur.t i.d.ty)
    (hprimary : BlockPrimaryFormersDenote cur inds b)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (hnames : names.val = inds.val.map (·.d.name))
    (hidx : idx.val.length = inds.val.length)
    (hresBound : res.val < arenaLen cur.t.u.levels)
    (hidxBounds : ∀ lv ∈ idx.val, lv.val < arenaLen cur.t.u.levels)
    (hrec : inductive.has_recursive_ctor cur.t cur.env ctors (alloc.vec.Vec.deref names) = .ok recursive)
    (hrun : inductive.declare_checked_inductives cur inds ctors (alloc.vec.Vec.deref names)
      recursive res (alloc.vec.Vec.deref idx) = .ok (.Ok (), cur')) :
    let ds := blockFormerRows first inds names recursive res idx
    BlockStageAt mode s k g ctr ds cur' prev.en.s ∧ ContextProgress cur' cur ∧ ArenasExtend cur cur' ∧
    (ds.map (·.name)).Nodup ∧ BlockRetainedChecker prev G cur' ∧
    BlockStageLevels cur' levels ps ∧ BlockStageGadgets cur' unary binary ∧
    ∃ (heads : Fin (memberCountT b reg) → SessionHead) (formerRows : List Model.Row),
      (∀ j, memberHeadT b reg j.val = some (heads j)) ∧ List.Forall₂ (DenotesRow cur') ds formerRows ∧
      ∀ j : Fin b.types.length, ∃ r, formerRows[j.val]? = some r ∧ SigEq (b.types[j]).sig r ∧
        ∃ refl nst resL idxL, DenotesLevel cur' res resL ∧
          (∃ h, idx.val[j.val]? = some h ∧ DenotesLevel cur' h idxL) ∧
          r.kind = .former b.params (roots.arity j.val) ((b.types[j]).ctors.map (·.sig.name))
            recursive refl nst
            (List.ofFn fun j => Model.SessionHead.close priv (heads j)) resL idxL := by
  sorry

/-- m3-inductive §2.2 S4. Continue S2's checker, open the positive constructor telescopes and
install the constructor rows. Use `stage_store_fields` and `store_for_context_inv` to select the
previous checker's ghost at a retained generation or `Ghost.init` after a refresh. In the retained
case the previous checker's invariant supplies the interpretation of its locals. The checker
returned by positivity supplies S5's locals and keeps the pre-insertion generation. -/
private theorem block_stage_ctors {mode : BlockStageMode}
    {s pre cur cur' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {prev ck ck' : check.Checker} {store spare : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {names idx params levels : alloc.vec.Vec U32} {res : U32} {recursive reflexive : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} {priv : Nat → Model.Name}
    {ps unary binary sp : List Model.Name} {rs : List Model.Row} {P : List OpenBinderT} {result : ULevel}
    {G : Layered.Nbe.Physical.Ghost} {Δ : Layered.Nbe.Ctx}
    {Q : Prop} (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr (blockFormerRows first inds names recursive res idx) cur prev.en.s)
    (hprevTag : prev.en.s.generation = some prev.en.context.generation)
    (hprev : Layered.Nbe.Physical.Inv (engineWorld prev.en) G Δ prev.en)
    (hinv : Model.Inv k) (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hclosed : ∀ c ∈ ctors.val, TermClosed cur.t c.d.ty)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (hentryRows : RepRows s k g) (habsent : BlockFormerAbsent g inds)
    (hcheckedFormers : reg ≠ List.nil → BlockCheckedFormerHeads roots priv)
    (hrootScope : reg ≠ List.nil → BlockExpandedRootScope roots cur inds priv)
    (hrootCone : Q → reg ≠ List.nil → BlockExpandedRootCone roots k sp rs)
    (hformerNames : ((blockFormerRows first inds names recursive res idx).map (·.name)).Nodup)
    (hretained : BlockRetainedChecker prev G cur)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hrec : inductive.has_recursive_ctor pre.t pre.env ctors (alloc.vec.Vec.deref names) = .ok recursive)
    (hdeclFormers : inductive.declare_checked_inductives pre inds ctors (alloc.vec.Vec.deref names) recursive res
      (alloc.vec.Vec.deref idx) = .ok (.Ok (), cur))
    (hnames : names.val = inds.val.map (·.d.«name»))
    (hflatInputs : reg = List.nil → BlockFlatCtorInputs cur roots inds ctors)
    (hflat : reg = List.nil →
      ∀ j c, ((b.types[j.val]?).bind (·.ctors[c.val]?)).map (·.sig.type.toOpen) = some (roots.root j c))
    (hparams : BlockStageParams cur priv params prev.en.locals P)
    (hlocals : LocalsIn prev.en.locals cur.t.scope)
    (hparamDims : P.length = b.params ∧ (P.map Prod.fst).Pairwise (· < ·))
    (hparamCount : first.params.val = b.params)
    (hunivs : List.Forall₂ (DenotesName cur) first.d.params.val ps)
    (hres : DenotesLevel cur res result) (hps : ps.Nodup)
    (hstore : parse.Input.stage_store cur prev.en.s cur.context = .ok (store, spare))
    (hstart : check.Checker.continuing cur.t cur.env cur.context store first.d.params false
      prev.en.locals prev.en.local_binders = .ok ck)
    (hrun : inductive.check_ctors ck ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
      res (alloc.vec.Vec.deref names) .Positive = .ok (.Ok (reflexive, shapes), ck'))
    (hdeclare : inductive.declare_constructors { cur with t := ck'.en.t } ctors first.params = .ok (.Ok (), cur')) :
    BlockStageAt mode s k g ctr
      (blockFormerRows first inds names recursive res idx ++ blockCtorRows first ctors) cur' ck'.en.s ∧
    ck'.en.env = cur.env ∧ ck'.en.context = cur.context ∧
    ck'.en.s.generation = some cur.context.generation ∧
    (∃ (G : Layered.Nbe.Physical.Ghost) (Δ : Layered.Nbe.Ctx),
      Layered.Nbe.Physical.Inv (engineWorld ck'.en) G Δ ck'.en ∧ BlockRetainedChecker ck' G cur') ∧
    ContextProgress cur' cur ∧
    BlockStageLevels cur' levels ps ∧ BlockStageGadgets cur' unary binary ∧
    BlockStageParams cur' priv params ck'.en.locals P ∧
    LocalsIn ck'.en.locals cur'.t.scope ∧
    (reg = List.nil → ∀ seeds, BlockSeeds b seeds → BlockSeedRefs (logical k.entries) b seeds) ∧
    ∃ trees : BlockOpenedCtors roots,
      (Q → BlockPublicCtorAuxFree b reg priv → BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees) ∧
      (recursive = false → ∀ j c x, trees.exits j c x = .ordinary) ∧
      BlockCtorShapes cur' ps P priv trees inds ctors shapes ∧ BlockCtorFieldCounts trees inds ctors ∧
      (Q → BlockPublicCtorAuxFree b reg priv → BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
        BlockFormerReadings host ν ps roots privHost result hps fe →
        ∀ (hi : Function.Injective (blockHostNames b reg.length ν privHost))
          (hf : ∀ j, host.ρ.coord (blockHostNames b reg.length ν privHost j) = none),
          ∃ ctor dims, BlockExpandedReadings host ν ps P trees privHost hps fe hi hf ctor dims)) ∧
      (reg = List.nil →
        ∃ (pub : BlockPublicCtors b)
          (dims : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val),
          BlockPublicCtorsLayout P pub ∧
          (∀ j c, pub.params j c = trees.params (Fin.castAdd reg.length j) (c.cast (dims j)) ∧
            pub.fields j c = trees.fields (Fin.castAdd reg.length j) (c.cast (dims j)) ∧
            pub.ret j c = trees.ret (Fin.castAdd reg.length j) (c.cast (dims j))) ∧
          BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
            BlockFormerReadings host ν ps roots privHost result hps fe →
            ∀ (hi : Function.Injective (blockPublicNames b ν))
              (hf : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none),
              ∃ pubCtor, (∀ j c, (pubCtor j c).nf = (pub.fields j c).length) ∧
                BlockPublicReadings host ν ps unary binary pub hps privHost fe hi hf pubCtor)) := by
  sorry

private def BlockEliminationAt {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (trees : BlockOpenedCtors roots) (onlyProp : Bool) {P : Pred} {ps : List Model.Name}
    (fe : FormerEv P.E ps.length (memberCountT b reg))
    (ctor : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (trees.fields j c).length) : Prop :=
  onlyProp = false →
    (1 < memberCountT b reg → Metalean.Level.one ≤ fe.level) ∧
    (memberCountT b reg = 1 → Metalean.Level.one ≤ fe.level ∨
      (∀ j : Fin (memberCountT b reg), ctorsOfT roots.outss j.val = 0) ∨
      ∃ (j : Fin (memberCountT b reg)) (c : Fin (ctorsOfT roots.outss j.val)),
        ctorsOfT roots.outss j.val = 1 ∧ ∀ x : Fin (trees.fields j c).length,
          OpenTermH.free ((trees.fields j c)[x]).1 ∈ (trees.ret j c).spine.2.drop b.params ∨
          (ctor j c).u ⟨x.val, by rw [dims]; exact x.isLt⟩ = .zero)

private def BlockKFlag {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (trees : BlockOpenedCtors roots) (result : ULevel) (kFlag : Bool) : Prop :=
  kFlag = true ↔ memberCountT b reg = 1 ∧ (∀ φ, result.eval φ = 0) ∧
    ∃ j c, ctorsOfT roots.outss j.val = 1 ∧ trees.fields j c = List.nil

/-- m3-inductive §2.2 S5. Continue S4's checker for the elimination test, take its store,
and prepare the recursor universe before starting the fresh S6 checker. As in S4, the generation
test determines which store ghost is available when the checker continues its locals. -/
private theorem block_stage_elimination {mode : BlockStageMode} {s cur : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {prev ck ck' : check.Checker}
    {store spare : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {first : inductive.Ind} {params levels recps : alloc.vec.Vec U32} {res elim : U32}
    {t : term.Terms} {ev : env.Environment} {onlyProp kFlag : Bool}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {trees : BlockOpenedCtors roots} {P : List OpenBinderT} {priv : Nat → Model.Name}
    {ps unary binary sp : List Model.Name} {rs : List Model.Row} {result : ULevel}
    {G : Layered.Nbe.Physical.Ghost} {Δ : Layered.Nbe.Ctx}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr ds cur prev.en.s) (hinv : Model.Inv k)
    (hprevTag : prev.en.s.generation = some prev.en.context.generation)
    (hprev : Layered.Nbe.Physical.Inv (engineWorld prev.en) G Δ prev.en)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (htrees : BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees)
    (hcounts : BlockCtorFieldCounts trees inds ctors)
    (hparams : BlockStageParams cur priv params prev.en.locals P)
    (hlocals : LocalsIn prev.en.locals cur.t.scope)
    (hretained : BlockRetainedChecker prev G cur)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hunivs : List.Forall₂ (DenotesName cur) first.d.params.val ps) (hps : ps.Nodup)
    (hres : DenotesLevel cur res result)
    (hstore : parse.Input.stage_store cur prev.en.s cur.context = .ok (store, spare))
    (hstart : check.Checker.continuing cur.t cur.env cur.context store first.d.params false
      prev.en.locals prev.en.local_binders = .ok ck)
    (hrun : inductive.eliminates_only_into_prop ck inds ctors (alloc.vec.Vec.deref params) res =
      .ok (.Ok onlyProp, ck'))
    (hk : (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq ck'.en.t res 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let c ← Slice.index_usize ctors 0#usize
              Result.ok (decide (c.fields = 0#usize))
            else Result.ok false
          else Result.ok false
        else Result.ok false) = .ok kFlag)
    (huniv : (if onlyProp then Result.ok (ck'.en.t, cur.env, first.d.params, 0#u32) else do
          let (n, env') ← inductive.fresh_universe cur.env (alloc.vec.Vec.deref first.d.params)
          let recps' ← alloc.vec.Vec.insert first.d.params 0#usize n
          let (elim', t') ← term.Terms.level ck'.en.t (.Param n)
          Result.ok (t', env', recps', elim')) = .ok (t, ev, recps, elim)) :
    let out := { cur with t, env := ev }
    BlockStageAt mode s k g ctr ds out ck'.en.s ∧
    ck'.en.s.generation = some out.context.generation ∧
    BlockStageLevels out levels ps ∧ BlockStageGadgets out unary binary ∧
    BlockKFlag trees result kFlag ∧
    (∃ (recUniverses : List Model.Name) (elimLevel : ULevel),
      List.Forall₂ (DenotesName out) recps.val recUniverses ∧ DenotesLevel out elim elimLevel ∧
      (if onlyProp then recUniverses = ps ∧ elimLevel = .zero
       else ∃ n, recUniverses = n :: ps ∧ n ∉ ps ∧ elimLevel = .param n)) ∧
    BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
      BlockFormerReadings host ν ps roots privHost result hps fe →
      ∀ hi hf ctor dims, BlockExpandedReadings host ν ps P trees privHost hps fe hi hf ctor dims →
        BlockEliminationAt (P := host) (ps := ps) trees onlyProp fe ctor dims ∧
        (reg = List.nil → ∀ (pub : BlockPublicCtors b)
          (hcounts : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val),
          (∀ j c, pub.fields j c = trees.fields (Fin.castAdd reg.length j) (c.cast (hcounts j))) →
          ∀ hiPub hfPub pubCtor,
            BlockPublicReadings host ν ps unary binary pub hps privHost fe hiPub hfPub pubCtor →
            ∀ hnf, BlockSupportAt host ν ps hps P trees pub privHost fe hiPub hfPub hi hf ctor pubCtor
              hcounts hnf)) := by
  sorry

private def BlockPackageLevels (pkg : GeneratedPackageT) : Prop :=
  ∀ m ∈ pkg, m.type.LevelsIn m.universes ∧
    ∀ rule ∈ m.rules, rule.rhs.LevelsIn m.universes ∧
      ∀ n ls, rule.rhs.HasConst n ls → n ∈ pkg.map (·.name) → ls = m.universes.map ULevel.param

private def DenotesGeneratedMember (cur : parse.Input) (resolve : GenHead → Model.Name)
    (raw : env.Decl) (m : GeneratedMemberG) : Prop :=
  let named := fun t : GenTerm => GenTerm.toTerm? (t.mapHead (GenHead.name ∘ resolve))
  DenotesName cur raw.name (resolve m.name) ∧
  List.Forall₂ (DenotesName cur) raw.params.val m.universes ∧
  (∃ tm, named m.type = some tm ∧ DenotesTerm cur raw.ty tm) ∧
  raw.unsafe_ = false ∧ raw.«partial» = false ∧
  ∃ (rules : alloc.vec.Vec env.Rule) (owner : U32) (np ni nm nmin : Usize),
    raw.kind = .Recursor np ni nm nmin rules m.k owner ∧ DenotesName cur owner (resolve m.owner) ∧
    np.val = m.nparams ∧ ni.val = m.nindices ∧ nm.val = m.nmotives ∧ nmin.val = m.nminors ∧
    List.Forall₂ (fun (r : env.Rule) (rule : GenHead × Nat × GenTerm) =>
      DenotesName cur r.ctor (resolve rule.1) ∧ r.nfields.val = rule.2.1 ∧
      ∃ tm, named rule.2.2 = some tm ∧ DenotesTerm cur r.rhs tm) rules.val m.rules

private theorem genTerm_close_map_toTerm {e : GenTerm} {t : Model.Term} (priv : Nat → Model.Name)
    (h : e.toTerm? = some t) :
    GenTerm.toTerm? (e.mapHead (GenHead.name ∘ GenHead.close priv)) = some t := by
  induction e generalizing t with
  | bound | free | sort | natLit | strLit => exact h
  | const head us =>
    cases head <;> simp [GenTerm.toTerm?] at h
    simpa [GenTerm.toTerm?, GenHead.close, OpenTermH.mapHead] using h
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨f', hf, a', ha, he⟩ := h
    simpa [OpenTermH.mapHead, GenTerm.toTerm?, ihf hf, iha ha] using he
  | letE A v b ihA ihv ihb =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨A', hA, v', hv, b', hb, he⟩ := h
    simpa [OpenTermH.mapHead, GenTerm.toTerm?, ihA hA, ihv hv, ihb hb] using he
  | proj head i s ih =>
    cases head <;> simp [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨s', hs, rfl⟩ := h
    simp [OpenTermH.mapHead, GenTerm.toTerm?, GenHead.close, ih hs]

/-- Successful conversion of a restored member reads only named heads, including in its rules.
Both closing functions therefore read the same names and terms. -/
private theorem restoredMember_close_independent
    {m : GeneratedMemberG} {restored : GeneratedMemberT}
    (h : m.toMemberT? = some restored) (p q : Nat → Model.Name) :
    GenHead.close p m.name = GenHead.close q m.name ∧
    GenHead.close p m.owner = GenHead.close q m.owner ∧
    GenTerm.toTerm? (m.type.mapHead (GenHead.name ∘ GenHead.close p)) =
      GenTerm.toTerm? (m.type.mapHead (GenHead.name ∘ GenHead.close q)) ∧
    ∀ r ∈ m.rules, GenHead.close p r.1 = GenHead.close q r.1 ∧
      GenTerm.toTerm? (r.2.2.mapHead (GenHead.name ∘ GenHead.close p)) =
        GenTerm.toTerm? (r.2.2.mapHead (GenHead.name ∘ GenHead.close q)) := by
  cases hname : m.name <;> simp only [GeneratedMemberG.toMemberT?, hname, reduceCtorEq] at h
  cases howner : m.owner <;> simp only [howner, reduceCtorEq] at h
  simp only [Bind.bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨ty, hty, rules, hrules, _⟩ := h
  refine ⟨rfl, rfl, (genTerm_close_map_toTerm p hty).trans (genTerm_close_map_toTerm q hty).symm, ?_⟩
  let convert : GenHead × Nat × GenTerm → Option Model.Rule := fun (hd, nf, rhs) => do
    let .name cn := hd | none
    let rhs' ← rhs.toTerm?
    pure ⟨cn, nf, rhs'⟩
  have hall : List.Forall₂ (fun r t => convert r = some t) m.rules rules :=
    List.mapM_eq_some_iff_forall₂.mp hrules
  have success : ∀ {xs ys}, List.Forall₂ (fun r t => convert r = some t) xs ys →
      ∀ r ∈ xs, ∃ t, convert r = some t := by
    intro xs ys rel
    induction rel with
    | nil => simp
    | cons hFirst _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hLater
      · exact ⟨_, hFirst⟩
      · exact ih r hLater
  intro r hr
  obtain ⟨t, hconverted⟩ := success hall r hr
  obtain ⟨hd, nf, rhs⟩ := r
  cases hd <;> simp [convert, Bind.bind, Option.bind_eq_some_iff, pure] at hconverted
  obtain ⟨tm, htm, _⟩ := hconverted
  exact ⟨rfl, (genTerm_close_map_toTerm p htm).trans (genTerm_close_map_toTerm q htm).symm⟩

/-- m3-inductive §2.2 S6. The generator starts with with_safety, which opens a fresh local context.
The side checks install the generated package, and install_rules resets the checking store. -/
private theorem block_stage_generate {mode : BlockStageMode} {s cur declared checked out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks store spare checkedStore outStore : nbe.Store} {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {recnames : Slice U32} {names idx levels recps : alloc.vec.Vec U32} {res elim : U32} {recursive kFlag : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {generated without : alloc.vec.Vec env.Decl} {known : nbe.Known}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {trees : BlockOpenedCtors roots} {P : List OpenBinderT}
    {ps unary binary recUniverses : List Model.Name} {elimLevel : ULevel}
    {priv : Nat → Model.Name} {resolve : GenHead → Model.Name}
    {result : ULevel} {sp : List Model.Name} {rs : List Model.Row}
    (hps : ps.Nodup) (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr
      (blockFormerRows first inds names recursive res idx ++ blockCtorRows first ctors) cur checks)
    (htag : checks.generation = some cur.context.generation)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (htrees : BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees)
    (hshapes : BlockCtorShapes cur ps P priv trees inds ctors shapes)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hrecps : List.Forall₂ (DenotesName cur) recps.val recUniverses)
    (helim : DenotesLevel cur elim elimLevel)
    (hresolve : (∀ n, resolve (.name n) = n) ∧ (∀ a, resolve (.privFam a) = priv a) ∧
      (∀ j : Fin b.types.length, ∃ n, recnames.val[j.val]? = some n ∧
        DenotesName cur n (.str (b.types[j]).sig.name "rec")) ∧
      (∀ a : Fin reg.length, ∃ n, recnames.val[b.types.length + a.val]? = some n ∧
        DenotesName cur n (resolve (.privRec a.val))) ∧
      (∀ (a : Fin reg.length) (c : Fin (ctorsOfT roots.outss (b.types.length + a.val))),
        ∃ (i : inductive.Ind) (ctor : inductive.Ctor),
        inds.val[b.types.length + a.val]? = some i ∧
        (ctors.val.filter (·.induct == i.d.name))[c.val]? = some ctor ∧
        DenotesName cur ctor.d.name (resolve (.privCtor a.val c.val))))
    (hstore : parse.Input.stage_store cur checks cur.context = .ok (store, spare))
    (hstart : check.Checker.with_safety cur.t cur.env cur.context store recps false = .ok ck)
    (hrun : inductive.recursor_declarations ck inds ctors (alloc.vec.Vec.deref shapes) recnames
      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kFlag elim = .ok (.Ok generated, ck'))
    (hknown : synthetic.Context.impl.known cur.context = .ok known)
    (hdeps : inductive.dependencies.check { cur with t := ck'.en.t } known inds ctors
      (alloc.vec.Vec.deref generated) = .ok (.Ok ()))
    (hwithout : inductive.without_rules (alloc.vec.Vec.deref generated) = .ok without)
    (hdeclare : inductive.declare { cur with t := ck'.en.t } (alloc.vec.Vec.deref without) =
      .ok (.Ok (), declared))
    (hcheck : inductive.check_computation_rules declared ck'.en.s (alloc.vec.Vec.deref generated) =
      .ok (.Ok (), checked, checkedStore))
    (hinstall : inductive.install_rules checked checkedStore (alloc.vec.Vec.deref generated) =
      .ok (out, outStore)) :
    BlockStageAt mode s k g ctr
      (blockFormerRows first inds names recursive res idx ++ blockCtorRows first ctors ++ generated.val)
      out outStore ∧
    ∃ genP sorts,
      let generatedViews := GenerateViewsT genP sorts (ps.map ULevel.param) (recUniverses.map ULevel.param)
        recUniverses elimLevel kFlag
      BlockGeneratorInput ps unary binary P trees genP sorts ∧
      List.Forall₂ (DenotesGeneratedMember out resolve) generated.val generatedViews ∧
      (reg = List.nil → ∃ pkg, generatedViews.mapM GeneratedMemberG.toMemberT? = some pkg ∧
        BlockPackageLevels pkg) ∧
      BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
        BlockFormerReadings host ν ps roots privHost result hps fe →
        BlockFormerBinderReadings host ν ps hps privHost fe genP (fun j => (sorts j).indices)) := by
  sorry

private def BlockDiscoveryLayout (rows : List Model.Row) (b : BlockDecl) (ps : List Model.Name)
    (containers : List (Model.Name × ContainerAt SessionHead Model.Name))
    (seeds : List (List (DExpr SessionHead))) (reg : Registry) (roots : BlockExpandedRoots b reg) : Prop :=
  BlockSeeds b seeds ∧
  ReplaceQueueAt (fun hd => match hd with
    | .name n => (containers.find? (·.1 == n)).map Prod.snd
    | .priv _ => none)
    ((b.types.map (·.sig.name)).map SessionHead.name) SessionHead.priv sessionLitSupport
    b.params (ps.map RawUniv.param) List.nil seeds roots.outss reg ∧
  roots.outss.length = memberCountT b reg ∧
  (∀ a : Fin reg.length,
    ∃ r ∈ rows, r.name = reg[a].key.containerOcc ∧
      ∃ np ni cs rec refl nst all res idx,
        r.kind = .former np ni cs rec refl nst all res idx ∧
        roots.arity (b.types.length + a.val) = ni ∧
        ∃ (fExpr rExpr peeled copied : DExpr SessionHead),
          OpenTerm.toClosedDExpr (roots.former (Fin.natAdd b.types.length a)) = some fExpr ∧
          OpenTerm.toClosedDExpr r.type.toOpen = some rExpr ∧
          DExpr.peelPis np rExpr = some peeled ∧
          DExpr.copyLevels r.params reg[a].key.rawLevels peeled = some copied ∧
          DExpr.peelPis b.params fExpr =
            some (DExpr.instTerms reg[a].key.abstractedParams 0 copied)) ∧
  ∀ j c, ∃ root body, OpenTerm.toClosedDExpr (roots.root j c) = some root ∧
    DExpr.peelPis b.params root = some body ∧ (roots.outss[j.val]?).bind (·[c.val]?) = some body

/-- The order on the registry is the order of the saved occurrence map, with one concrete
kernel name and occurrence handle per auxiliary. -/
private def BlockRegistryDenotes {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg)
    (cur : parse.Input) (nst : inductive.Nested) (priv : Nat → Model.Name) : Prop :=
  nst.mapping.val.length = reg.length ∧
  (∀ a : Fin reg.length, ∃ nm occ,
    nst.mapping.val[a.val]? = some (nm, occ) ∧ DenotesName cur nm (priv a.val) ∧
    ∃ i, nst.inds.val[b.types.length + a.val]? = some i ∧ i.d.name = nm ∧
      DenotesTerm cur occ
        (OpenTerm.close priv (OpenTermH.apps
          (.const (.name reg[a].key.containerOcc) (reg[a].key.rawLevels.map ULevel.ofRaw))
          (reg[a].key.abstractedParams.map OpenTerm.ofDExpr |>.map (OpenTermH.openAt
            ((nst.params.val.filterMap fun v =>
              match termCell cur.t.scope v.val with | some (.Free x) => some x.val | _ => none))))))) ∧
  BlockStageRootsDenote roots cur (alloc.vec.Vec.deref nst.inds) (alloc.vec.Vec.deref nst.ctors) priv

/-- Each constructor triple recorded by `add_auxiliary_ctor` pairs the concrete auxiliary
constructor with its container's original constructor in family-major order. -/
private def BlockAuxCtorMap (rows : List Model.Row) {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (cur : parse.Input) (nst : inductive.Nested)
    (ctorNames : Fin reg.length → List Model.Name) : Prop :=
  (∀ a, (ctorNames a).length = ctorsOfT roots.outss (b.types.length + a.val) ∧
    ∃ row ∈ rows, row.name = reg[a].key.containerOcc ∧
      ∃ np ni rec refl nstCount all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nstCount all res idx) ∧
  ∀ an cn aux, (an, cn, aux) ∈ nst.ctor_mapping.val ↔
    ∃ (a : Fin reg.length) (c : Fin (ctorsOfT roots.outss (b.types.length + a.val)))
      (i : inductive.Ind) (ctor : inductive.Ctor) (label : Model.Name),
      nst.inds.val[b.types.length + a.val]? = some i ∧ i.d.name = aux ∧
      (nst.ctors.val.filter (·.induct == aux))[c.val]? = some ctor ∧ ctor.d.name = an ∧
      (ctorNames a)[c.val]? = some label ∧ DenotesName cur cn label

private def BlockContainerDimensions (P : Pred) (ν : Renaming) {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (cur : parse.Input) (nst : inductive.Nested) : Prop :=
  (∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val) ∧
  ∀ a : Fin reg.length,
    ∃ (J : Metalean.IndSig) (η : Metalean.Head _ (.inductive J)) (sort : Fin J.nsorts),
      P.ρ.coord (ν.f reg[a].key.containerOcc) = some (.ind η sort) ∧
      J.nctors sort = ctorsOfT roots.outss (b.types.length + a.val) ∧
        ∀ c : Fin (J.nctors sort), ∃ i ctor,
          nst.inds.val[b.types.length + a.val]? = some i ∧
          (nst.ctors.val.filter (·.induct == i.d.name))[c.val]? = some ctor ∧
          ctor.fields.val = J.allCtorArity (.inl sort) c ∧ CtorHandlesIn cur.t ctor

/-- m3-inductive §2.2 N1. Discovery produces the catalogue, the registry and the expanded trees.
Container coordinates and arities are read from the host before N3 builds its constructor evidence.
The catalogue's queried names are justified after the submitted constructors are checked. -/
private theorem block_stage_discover {s cur mid out : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {checks checks' : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {hdr : inductive.BlockHeader} {nst nst' : inductive.Nested}
    {b : BlockDecl} {ps unary binary sp : List Model.Name} {rs : List Model.Row}
    (hsp : BlockStageSpells k sp)
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hmid : BlockStageInv s k g ctr List.nil cur checks)
    (hinputs : BlockInputsWF cur inds.val ctors.val) (hhdr : BlockHeaderWF cur hdr)
    (hden : DenotesBlockInputs cur inds.val ctors.val hdr b)
    (hclosedInds : ∀ i ∈ inds.val, TermClosed cur.t i.d.ty)
    (hclosedCtors : ∀ c ∈ ctors.val, TermClosed cur.t c.d.ty)
    (hps : List.Forall₂ (DenotesName cur) hdr.ps.val ps)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hids : ∀ c ∈ ctors.val, c.d.identity = none)
    (hfresh : BlockStageFresh g inds ctors List.nil)
    (hnestedNames : ∀ n ∈ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name),
      env.Environment.has_root cur.env n (toStr "_nested") = .ok false)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hnew : inductive.Nested.new cur checks inds ctors = .ok (.Ok nst, mid, checks'))
    (hreplace : inductive.Nested.replace_ctors nst mid = .ok (.Ok (), nst', out)) :
    BlockStageInv s k g ctr List.nil out checks' ∧ NestedWF nst' out ∧
    (∀ i ∈ nst'.inds.val, TermClosed out.t i.d.ty) ∧
    (∀ c ∈ nst'.ctors.val, TermClosed out.t c.d.ty) ∧
    nst'.unsafe_ = false ∧ List.Forall₂ (DenotesName out) nst'.ps.val ps ∧
    nst'.np.val = b.params ∧ BlockStageLevels out nst'.levels ps ∧ BlockStageGadgets out unary binary ∧
    inds.val.length = b.types.length ∧ nst'.inds.val.take b.types.length = inds.val ∧
    (ctors.val.map (·.d.name)) <+: (nst'.ctors.val.map (·.d.name)) ∧
    (nst'.mapping.val.map Prod.fst).Nodup ∧
    BlockFormerAbsent g (alloc.vec.Vec.deref nst'.inds) ∧
    ∃ (containers : List (Model.Name × ContainerAt SessionHead Model.Name))
      (seeds : List (List (DExpr SessionHead))) (reg : Registry)
      (roots : BlockExpandedRoots b reg) (priv : Nat → Model.Name)
      (ctorNames : Fin reg.length → List Model.Name) (P : List OpenBinderT),
      BlockRegistryDenotes roots out nst' priv ∧ BlockPrimaryRoots roots ∧ BlockSeeds b seeds ∧
      BlockExpandedRootScope roots out (alloc.vec.Vec.deref nst'.inds) priv ∧
      (BlockSeedRefs (logical k.entries) b seeds → BlockExpandedRootCone roots k sp rs) ∧
      (BlockSeedRefs (logical k.entries) b seeds →
        (∃ gp : GroupPartition (logical k.entries) reg, BlockGroupsMatch nst' gp) ∧
        BlockAuxCtorMap (logical k.entries) roots out nst' ctorNames ∧
        BlockDiscoveryLayout (logical k.entries) b ps containers seeds reg roots) ∧
      P.length = b.params ∧ (P.map Prod.fst).Nodup ∧ BlockStageParams out priv nst'.params nst'.locals P ∧
      BlockPrimaryFormersDenote out (alloc.vec.Vec.deref nst'.inds) b ∧
      (BlockSeedRefs (logical k.entries) b seeds →
        ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds) ∧
      (BlockSeedRefs (logical k.entries) b seeds →
        BlockAtHosts k b sp rs (fun P ν => BlockContainerDimensions P ν roots out nst')) := by
  sorry

/-- m3-inductive §2.2 N2. Check the static group partition and reserve, in registry order,
both the recursor names used inside the save and the public restoration names.
`Nested.recursor_names` checks each public name with `Environment.taken` (inductive.rs:2790).
`taken` tests both the declaration map and existing recursor reservations (env.rs:754). -/
private theorem block_stage_group_names {s cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {nst nst' : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {ps unary binary : List Model.Name}
    {recnames : Slice U32} {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {order : alloc.vec.Vec Usize} {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {priv : Nat → Model.Name} {ctorNames : Fin reg.length → List Model.Name} {P : List OpenBinderT}
    {Q : Prop} {sp : List Model.Name} {rs : List Model.Row}
    (hmid : BlockStageInv s k g ctr List.nil cur checks) (hnst : NestedWF nst cur)
    (hclosedInds : ∀ i ∈ nst.inds.val, TermClosed cur.t i.d.ty)
    (habsent : BlockFormerAbsent g (alloc.vec.Vec.deref nst.inds))
    (hrootScope : BlockExpandedRootScope roots cur (alloc.vec.Vec.deref nst.inds) priv)
    (hrootCone : Q → BlockExpandedRootCone roots k sp rs)
    (hclosedCtors : ∀ c ∈ nst.ctors.val, TermClosed cur.t c.d.ty)
    (hreg : BlockRegistryDenotes roots cur nst priv) (hnonempty : nst.mapping.val ≠ List.nil)
    (hgroups : Q → ∃ gp : GroupPartition (logical k.entries) reg, BlockGroupsMatch nst gp)
    (hctorMap : Q → BlockAuxCtorMap (logical k.entries) roots cur nst ctorNames)
    (hsavedParams : BlockStageParams cur priv nst.params nst.locals P)
    (hpublic : BlockPrimaryFormersDenote cur inds b)
    (hsubmitted : inds.val.length = b.types.length ∧ nst.inds.val.take b.types.length = inds.val)
    (hpublicCtors : (ctors.val.map (·.d.name)) <+: (nst.ctors.val.map (·.d.name)))
    (hsafe : nst.unsafe_ = false) (hunivs : List.Forall₂ (DenotesName cur) nst.ps.val ps)
    (hnp : nst.np.val = b.params) (hlevels : BlockStageLevels cur nst.levels ps)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hfresh : BlockStageFresh g inds ctors recnames.val)
    (hrec : BlockPrimaryRecNames cur recnames b)
    (hrecFreshModel : ∀ n ∈ recnames.val, ∀ nm, DenotesName cur n nm → FreshName k.entries nm)
    (hgroup : inductive.Nested.group_order nst cur = .ok (.Ok order))
    (hcount : inductive.Nested.set_nested_count nst (alloc.vec.Vec.len nst.mapping) = .ok nst')
    (hrun : inductive.Nested.recursor_names nst' cur inds recnames = .ok (.Ok (aux, recmap), out)) :
    BlockStageInv s k g ctr List.nil out checks ∧ NestedWF nst' out ∧
    (∀ i ∈ nst'.inds.val, TermClosed out.t i.d.ty) ∧
    (∀ c ∈ nst'.ctors.val, TermClosed out.t c.d.ty) ∧
    nst'.unsafe_ = false ∧ List.Forall₂ (DenotesName out) nst'.ps.val ps ∧
    nst'.np.val = b.params ∧ BlockStageLevels out nst'.levels ps ∧ BlockStageGadgets out unary binary ∧
    BlockRegistryDenotes roots out nst' priv ∧
    BlockFormerAbsent g (alloc.vec.Vec.deref nst'.inds) ∧
    BlockExpandedRootScope roots out (alloc.vec.Vec.deref nst'.inds) priv ∧
    (Q → BlockExpandedRootCone roots k sp rs) ∧
    (Q → BlockStageGroupOrder (logical k.entries) roots nst' order ∧
      BlockAuxCtorMap (logical k.entries) roots out nst' ctorNames) ∧
    BlockStageParams out priv nst'.params nst'.locals P ∧
    nst'.inds.val.take b.types.length = inds.val.map (fun d => { d with nested := alloc.vec.Vec.len nst'.mapping }) ∧
    BlockPrimaryRecNames out recnames b ∧
    aux.val = recnames.val ++ recmap.val.map Prod.fst ∧ recmap.val.length = reg.length ∧
    (∀ n ∈ recnames.val ++ recmap.val.map Prod.snd, g.rows n = none) ∧
    (∀ n ∈ recnames.val ++ recmap.val.map Prod.snd,
      ∀ nm, DenotesName out n nm → FreshName k.entries nm) ∧
    (recnames.val ++ recmap.val.map Prod.snd ++ inds.val.map (·.d.name) ++
      ctors.val.map (·.d.name)).Nodup ∧
    (∀ a : Fin reg.length, ∃ first old new, b.types[0]? = some first ∧
      recmap.val[a.val]? = some (old, new) ∧ aux.val[b.types.length + a.val]? = some old ∧
      DenotesName out old (.str (priv a.val) "rec") ∧
      DenotesName out new (.str first.sig.name s!"rec_{a.val + 1}")) := by
  sorry

private def blockStageRestoreMaps (b : BlockDecl) (reg : Registry) (genP : List (OpenBinderH GenHead))
    (ctorNames : Fin reg.length → List Model.Name) : RestoreMaps where
  template
    | .privFam a => if h : a < reg.length then
        some (auxTemplate genP reg[a].key reg[a].key.containerOcc) else none
    | .privCtor a c => if h : a < reg.length then
        ((ctorNames ⟨a, h⟩)[c]?).map (auxTemplate genP reg[a].key) else none
    | _ => none
  recName
    | .privRec a => (b.types[0]?).map fun t => .name (.str t.sig.name s!"rec_{a + 1}")
    | _ => none
  ownerName
    | .privFam a => (reg[a]?).map fun e => .name e.key.containerOcc
    | _ => none
  ctorLabel
    | .privCtor a c => if h : a < reg.length then
        ((ctorNames ⟨a, h⟩)[c]?).map .name else none
    | _ => none

private def BlockRestoreLayout (rows : List Model.Row) (b : BlockDecl) (reg : Registry)
    (genP : List (OpenBinderH GenHead)) (generated restored : List GeneratedMemberG)
    (pkg : GeneratedPackageT) (ctorNames : Fin reg.length → List Model.Name) : Prop :=
    (∀ a, ∃ row ∈ rows, row.name = reg[a].key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx) ∧
    let M := blockStageRestoreMaps b reg genP ctorNames
    RestoreViewsT reg.isEmpty genP M.template M.recName M.ownerName M.ctorLabel generated = some restored ∧
    restored.mapM GeneratedMemberG.toMemberT? = some pkg

private def BlockEntryLevelAt (P : Pred) (ν : Renaming) (ps : List Model.Name)
    {p : Nat} {reg : Registry} (fe : FormerEv P.E ps.length (p + reg.length)) : Prop :=
  ∀ (a : Fin reg.length) (J : Metalean.IndSig) (η : Metalean.Head _ (.inductive J))
    (sort : Fin J.nsorts) (us : Fin J.nlevels → Metalean.Level ps.length),
    P.ρ.coord (ν.f reg[a].key.containerOcc) = some (.ind η sort) →
    (∃ h : reg[a].key.rawLevels.length = J.nlevels, ∀ i : Fin J.nlevels,
      ULevel.Denotes ps (ULevel.ofRaw (reg[a].key.rawLevels[i.val]'(by rw [h]; exact i.isLt))) (us i)) →
    (P.E.get η).block.level{us} = fe.level

/-- m3-inductive §2.2 N3 and §1.5. Run the expanded block while the declaration map is saved,
check container levels, and restore the recursor package and the original declaration lookups.
Discovery supplies a private family occurrence in an expanded constructor domain, so the
recursive scan succeeds. Generation follows the auxiliary name list and restoration replaces
its auxiliary suffix in order. Successful S3 and S4 insertions establish expanded-row freshness
against the saved declaration map. -/
private theorem block_stage_auxiliary {s cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks scratch : nbe.Store} {reply : DeclMapReply} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {restoredRaw : alloc.vec.Vec env.Decl} {idx : alloc.vec.Vec U32} {res : U32}
    {recursive reflexive : Bool} {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {priv : Nat → Model.Name} {ps unary binary sp : List Model.Name} {rs : List Model.Row}
    {ctorNames : Fin reg.length → List Model.Name} {P : List OpenBinderT} {Q : Prop}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageInv s k g ctr List.nil cur checks) (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ArcReplyOK cur.env.decls reply) (hnst : NestedWF nst cur)
    (hclosedInds : ∀ i ∈ nst.inds.val, TermClosed cur.t i.d.ty)
    (hclosedCtors : ∀ c ∈ nst.ctors.val, TermClosed cur.t c.d.ty)
    {containers : List (Model.Name × ContainerAt SessionHead Model.Name)}
    {seeds : List (List (DExpr SessionHead))}
    (hdiscovery : Q → BlockDiscoveryLayout (logical k.entries) b ps containers seeds reg roots)
    (hreg : BlockRegistryDenotes roots cur nst priv) (hnonempty : reg ≠ List.nil)
    (hprimary : BlockPrimaryFormersDenote cur (alloc.vec.Vec.deref nst.inds) b)
    (hprimaryRoots : BlockPrimaryRoots roots)
    (habsent : BlockFormerAbsent g (alloc.vec.Vec.deref nst.inds))
    (hrootScope : BlockExpandedRootScope roots cur (alloc.vec.Vec.deref nst.inds) priv)
    (hrootCone : Q → BlockExpandedRootCone roots k sp rs)
    (hctorMap : Q → BlockAuxCtorMap (logical k.entries) roots cur nst ctorNames)
    (hsavedParams : BlockStageParams cur priv nst.params nst.locals P)
    (hparamDims : P.length = b.params ∧ (P.map Prod.fst).Nodup)
    (hsubmitted : inds.val.length = b.types.length ∧
      nst.inds.val.take b.types.length = inds.val.map (fun d => { d with nested := alloc.vec.Vec.len nst.mapping }))
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hsafe : nst.unsafe_ = false) (hps : ps.Nodup)
    (hunivs : List.Forall₂ (DenotesName cur) nst.ps.val ps)
    (hnp : nst.np.val = b.params) (hlevels : BlockStageLevels cur nst.levels ps)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hrec : BlockPrimaryRecNames cur recnames b)
    (hauxNames : aux.val = recnames.val ++ recmap.val.map Prod.fst)
    (hmapLength : recmap.val.length = reg.length)
    (hmap : ∀ a : Fin reg.length, ∃ first old new, b.types[0]? = some first ∧
      recmap.val[a.val]? = some (old, new) ∧ aux.val[b.types.length + a.val]? = some old ∧
      DenotesName cur old (.str (priv a.val) "rec") ∧
      DenotesName cur new (.str first.sig.name s!"rec_{a.val + 1}"))
    (hdims : Q → BlockAtHosts k b sp rs (fun P ν => BlockContainerDimensions P ν roots cur nst))
    (hrun : withSavedDeclsGenAuxReply reply cur (checks, nst, inds, ctors, aux, recmap) =
      .ok (.Ok (recursive, reflexive, res, idx, restoredRaw), out, (scratch, nst, inds, ctors, aux, recmap))) :
    BlockStageInv s k g ctr List.nil out scratch ∧ ArenasExtend cur out ∧ NestedWF nst out ∧
    BlockExpandedRootScope roots out (alloc.vec.Vec.deref nst.inds) priv ∧
    restoredRaw.val.map (·.name) = recnames.val ++ recmap.val.map Prod.snd ∧
    (nst.mapping.val.map Prod.fst).Nodup ∧ res.val < arenaLen out.t.u.levels ∧ recursive = true ∧
    idx.val.length = b.types.length ∧ (∀ lv ∈ idx.val, lv.val < arenaLen out.t.u.levels) ∧
    BlockStageLevels out nst.levels ps ∧ BlockStageGadgets out unary binary ∧
    ∃ (saved : env.SavedDecls) (ev : env.Environment) (generatedAt : parse.Input)
      (scratchGen : nbe.Store) (first : inductive.Ind) (names fullIdx : alloc.vec.Vec U32)
      (generatedRaw : alloc.vec.Vec env.Decl) (result : ULevel) (indexLevels : List ULevel)
      (trees : BlockOpenedCtors roots) (onlyProp kFlag : Bool)
      (recUniverses : List Model.Name) (elim : ULevel) (genP : List (OpenBinderH GenHead))
      (sorts : Fin (memberCountT b reg) → GenSortT (memberCountT b reg))
      (restored : List GeneratedMemberG) (pkg : GeneratedPackageT) (resolve : GenHead → Model.Name),
      let entry := { cur with env := ev, transaction_failed := true }
      saveDeclsReply cur.env reply = .ok (saved, ev) ∧
      nst.inds.val[0]? = some first ∧ names.val = nst.inds.val.map (·.d.name) ∧
      BlockStageInvDuringSave s cur saved k g ctr entry List.nil entry checks ∧
      inductive.generate_inner entry checks (alloc.vec.Vec.deref nst.inds) (alloc.vec.Vec.deref nst.ctors)
        (alloc.vec.Vec.deref aux) =
        .ok (.Ok (generatedRaw, recursive, reflexive, res, fullIdx), generatedAt, scratchGen) ∧
      BlockStageInvDuringSave s cur saved k g ctr entry
        (blockFormerRows first (alloc.vec.Vec.deref nst.inds) names recursive res fullIdx ++
          blockCtorRows first (alloc.vec.Vec.deref nst.ctors) ++ generatedRaw.val) generatedAt scratchGen ∧
      idx.val = fullIdx.val.take b.types.length ∧
      DenotesLevel out res result ∧ List.Forall₂ (DenotesLevel out) idx.val indexLevels ∧
      indexLevels.length = b.types.length ∧
      P.length = b.params ∧ (P.map Prod.fst).Nodup ∧
      BlockStageParams out priv nst.params nst.locals P ∧
      (Q → BlockPublicCtorAuxFree b reg priv →
        BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees) ∧ BlockKFlag trees result kFlag ∧
      (if onlyProp then recUniverses = ps ∧ elim = .zero
       else ∃ n, recUniverses = n :: ps ∧ n ∉ ps ∧ elim = .param n) ∧
      (Q → BlockPublicCtorAuxFree b reg priv →
        BlockGeneratorInput ps unary binary P trees genP sorts ∧
        (∀ n, resolve (.name n) = n) ∧ (∀ a, resolve (.privFam a) = priv a) ∧
        let generated := GenerateViewsT genP sorts (ps.map ULevel.param) (recUniverses.map ULevel.param)
          recUniverses elim kFlag
        List.Forall₂ (DenotesGeneratedMember generatedAt resolve) generatedRaw.val generated ∧
        BlockRestoreLayout (logical k.entries) b reg genP generated restored pkg ctorNames ∧ BlockPackageLevels pkg ∧
        List.Forall₂ (DenotesGeneratedMember out (GenHead.close (fun _ => .anonymous)))
          restoredRaw.val restored ∧
        BlockAtHosts k b sp rs (fun host ν => ∀ privHost,
          ∃ fe, BlockFormerReadings host ν ps roots privHost result hps fe ∧
            BlockFormerBinderReadings host ν ps hps privHost fe genP (fun j => (sorts j).indices) ∧
            BlockEntryLevelAt host ν ps (reg := reg) fe ∧
            ∀ (hi : Function.Injective (blockHostNames b reg.length ν privHost))
              (hf : ∀ j, host.ρ.coord (blockHostNames b reg.length ν privHost j) = none),
              ∃ ctor dims, BlockExpandedReadings host ν ps P trees privHost hps fe hi hf ctor dims ∧
                BlockEliminationAt (P := host) (ps := ps) trees onlyProp fe ctor dims ∧
                ∀ (pub : BlockPublicCtors b)
                  (hcounts : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val),
                  BlockPublicCtorsLayout P pub →
                  ∀ hiPub hfPub pubCtor,
                    BlockPublicReadings host ν ps unary binary pub hps privHost fe hiPub hfPub pubCtor →
                    (∀ j c, (pubCtor j c).nf = (pub.fields j c).length) →
                    ∀ hnf, BlockSupportAt host ν ps hps P trees pub privHost fe hiPub hfPub hi hf ctor
                      pubCtor hcounts hnf))
      := by
  sorry

/-- m3-inductive §2.2 N5. Install the primary formers, then check the public constructors and
the saved occurrences in the public family-axiom world before installing the public constructors.
The former rows use the true recursive flag supplied by N3. The occurrence checker selects at
the pre-insertion generation, which its returned store keeps. -/
private theorem block_stage_public {s cur fState cState oState out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {checks store cStore oStore : nbe.Store}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {first : inductive.Ind} {hdr : inductive.BlockHeader} {names idx : alloc.vec.Vec U32} {res : U32}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {priv : Nat → Model.Name} {ps unary binary sp : List Model.Name} {rs : List Model.Row}
    {P : List OpenBinderT} {trees : BlockOpenedCtors roots} {result : ULevel} {Q : Prop}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageInv s k g ctr List.nil cur checks) (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hnst : NestedWF nst cur) (hreg : BlockRegistryDenotes roots cur nst priv)
    (hrootScope : BlockExpandedRootScope roots cur (alloc.vec.Vec.deref nst.inds) priv)
    (habsent : BlockFormerAbsent g (alloc.vec.Vec.deref nst.inds))
    (hsafe : nst.unsafe_ = false) (hunivs : List.Forall₂ (DenotesName cur) nst.ps.val ps)
    (hnp : nst.np.val = b.params) (hlevels : BlockStageLevels cur nst.levels ps)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hparams : BlockStageParams cur priv nst.params nst.locals P)
    (hparamDims : P.length = b.params ∧ (P.map Prod.fst).Nodup)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hclosedInds : ∀ i ∈ inds.val, TermClosed cur.t i.d.ty)
    (hclosedCtors : ∀ c ∈ ctors.val, TermClosed cur.t c.d.ty)
    (hden : DenotesBlockInputs cur inds.val ctors.val hdr b)
    (hfresh : BlockStageFresh g inds ctors List.nil)
    (hnames : names.val = inds.val.map (·.d.name)) (hidx : idx.val.length = inds.val.length)
    (hres : DenotesLevel cur res result) (hps : ps.Nodup)
    (hidxBounds : ∀ lv ∈ idx.val, lv.val < arenaLen cur.t.u.levels)
    (hDims : Q → BlockAtHosts k b sp rs (fun host ν => BlockContainerDimensions host ν roots cur nst))
    (hreset : nbe.Store.reset_keeping_verdicts checks = .ok store)
    (hformers : inductive.declare_inductives cur inds true res (alloc.vec.Vec.deref idx) =
      .ok (.Ok (), fState))
    (hctors : inductive.Nested.check_original_ctors nst fState store inds ctors res =
      .ok (.Ok (), cState, cStore))
    (hocc : inductive.Nested.check_occurrences nst cState cStore = .ok (.Ok (), oState, oStore))
    (hdeclare : inductive.declare_constructors oState ctors first.params = .ok (.Ok (), out)) :
    BlockStageInv s k g ctr (blockFormerRows first inds names true res idx ++ blockCtorRows first ctors)
      out oStore ∧ ArenasExtend cur out ∧
    oStore.generation = some oState.context.generation ∧ ContextProgress out oState ∧
    oState.context.generation.val ≤ out.context.generation.val ∧
    BlockStageLevels out nst.levels ps ∧ BlockStageGadgets out unary binary ∧
    (∀ seeds, BlockSeeds b seeds → BlockSeedRefs (logical k.entries) b seeds) ∧
    BlockPublicCtorAuxFree b reg priv ∧
    ∃ pub : BlockPublicCtors b, BlockPublicCtorsLayout P pub ∧
      (Q → BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
        BlockFormerReadings host ν ps roots privHost result hps fe →
        BlockEntryLevelAt host ν ps (reg := reg) fe →
        ∀ (hiPub : Function.Injective (blockPublicNames b ν))
          (hfPub : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
          (hiExp : Function.Injective (blockHostNames b reg.length ν privHost))
          (hfExp : ∀ j, host.ρ.coord (blockHostNames b reg.length ν privHost j) = none)
          ctor dimsCtor,
          BlockExpandedReadings host ν ps P trees privHost hps fe hiExp hfExp ctor dimsCtor →
          ∃ (pubCtor : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → PubCtorEv fe j)
            (entry : (a : Fin reg.length) → EntryEv fe a)
            (dims : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val)
            (nf : ∀ j c, (pubCtor j c).nf = (ctor (Fin.castAdd reg.length j) (c.cast (dims j))).nf),
            (∀ j c, (pubCtor j c).nf = (pub.fields j c).length) ∧
            (∀ a, ∃ dec, host.ρ.indDecor (entry a).η = some dec) ∧
            (∃ hcount : ∀ a : Fin reg.length,
              (entry a).J.nctors (entry a).sort = ctorsOfT roots.outss (b.types.length + a.val),
              ∀ (a : Fin reg.length) (c : Fin ((entry a).J.nctors (entry a).sort)),
                (ctor (Fin.natAdd b.types.length a) (c.cast (hcount a))).nf =
                  (entry a).J.allCtorArity (.inl (entry a).sort) c) ∧
            BlockPublicReadings host ν ps unary binary pub hps privHost fe hiPub hfPub pubCtor ∧
            BlockEntryReadings host ν ps hps privHost fe hiPub hfPub entry)) := by
  sorry

/-- m3-inductive §2.2 N6. The restored checks can refuse. On success the installed rows denote
the restored package, with the universe and parameter restrictions of InstalledPackageT. -/
private theorem block_stage_install_restored {s cur declared restoredChecked rulesChecked out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {checks rStore cStore outStore : nbe.Store}
    {ds : List env.Decl} {front : List Model.Row} {b : BlockDecl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {context : alloc.sync.Arc synthetic.Context} {known : nbe.Known}
    {restored without : alloc.vec.Vec env.Decl} {pkg : GeneratedPackageT} {views : List GeneratedMemberG}
    (hmid : BlockStageInv s k g ctr ds cur checks)
    (htag : ∃ gen, checks.generation = some gen ∧ gen.val ≤ cur.context.generation.val)
    (hfront : List.Forall₂ (DenotesRow cur) ds front)
    (hfrontLength : front.length = b.types.length + totalCtorsT b)
    (hinputs : BlockInputsWF cur inds.val ctors.val)
    (hpkg : views.mapM GeneratedMemberG.toMemberT? = some pkg)
    (hden : List.Forall₂ (DenotesGeneratedMember cur (GenHead.close (fun _ => .anonymous))) restored.val views)
    (hlevels : BlockPackageLevels pkg)
    (hfresh : (restored.val.map (·.name) ++ ds.map (·.name)).Nodup ∧
      ∀ d ∈ restored.val, g.rows d.name = none)
    (hcontext : parse.views.Input.context cur = .ok context)
    (hknown : synthetic.Context.impl.known (alloc.sync.Arc.deref context) = .ok known)
    (hdeps : inductive.dependencies.check cur known inds ctors (alloc.vec.Vec.deref restored) =
      .ok (.Ok ()))
    (hwithout : inductive.without_rules (alloc.vec.Vec.deref restored) = .ok without)
    (hdeclare : inductive.declare cur (alloc.vec.Vec.deref without) = .ok (.Ok (), declared))
    (hcheckRestored : inductive.check_all_restored declared checks (alloc.vec.Vec.deref restored) =
      .ok (.Ok (), restoredChecked, rStore))
    (hcheckRules : inductive.check_computation_rules restoredChecked rStore (alloc.vec.Vec.deref restored) =
      .ok (.Ok (), rulesChecked, cStore))
    (hinstall : inductive.install_rules rulesChecked cStore (alloc.vec.Vec.deref restored) = .ok (out, outStore)) :
    BlockStageInv s k g ctr (ds ++ restored.val) out outStore ∧ ArenasExtend cur out ∧
    ∃ rs, List.Forall₂ (DenotesRow out) restored.val rs ∧
      InstalledPackageT (front ++ rs) b.types.length (totalCtorsT b) pkg := by
  sorry


end BlockStages

/-! ### Front, routing and finish of an accepted safe block, and the witness assembly (m3-inductive §2.1–2.3, §2.5)

S0, S1 and S7 of §2.2 and the composition of the stages into the conclusions of `check_block_reply_safe_run`. -/

section BlockAssembly

open Model
open Leap.SessionTheory (SessionHead DExpr ContainerAt ReplaceQueueAt sessionLitSupport)

/-- The hash set of names `reserve_names` returns and `check_block_with_store` extends. -/
abbrev NameSet := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- Membership in a `NameSet`. -/
def NameSet.Mem (used : NameSet) (n : U32) : Prop := (used.map.contents.lookup n).isSome

/-- The former row `install_inductive_metadata` writes for `i` (`inductive.rs:3810-3844`): `i.d` with its final
kind and identity. -/
def blockFinalFormerRow (i : inductive.Ind) (recursive reflexive : Bool) (nested : Usize) (result index : U32) :
    env.Decl :=
  { i.d with
    kind := .Inductive i.params i.indices i.ctors recursive reflexive nested i.all result index
    identity := some (alloc.sync.Arc.new
      (.Inductive i.params i.indices i.ctors i.all nested recursive reflexive i.d.unsafe_)) }

/-- The final former rows, one per submitted former and its index level, in order. -/
def blockFinalFormerRows (inds : List inductive.Ind) (recursive reflexive : Bool) (nested : Usize) (result : U32)
    (idx : List U32) : List env.Decl :=
  (inds.zip idx).map fun (i, index) => blockFinalFormerRow i recursive reflexive nested result index

/-- m3-inductive §2.2 S0: what the front checks of an accepted safe block hand to the routes, at the input `cur`
after `reserved_recursor_names`, with the package store `checks` taken from the represented input `s₁`. -/
structure BlockFrontOut (s₁ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (b : BlockDecl) (first : inductive.Ind) (ps : List Model.Name) (recnames : alloc.vec.Vec U32) (used : NameSet)
    (cur : parse.Input) (checks : nbe.Store) : Prop where
  /-- §2.4 at the empty stage, anchored at the represented input. -/
  stage : BlockStageInv s₁ k g ctr List.nil cur checks
  /-- Only the fields `BlockInputFrame` names have changed since `s₁`. -/
  frame : BlockInputFrame s₁ cur
  /-- `RepCaches.literals` and `RepCaches.entry` at `cur`, for the frame's changed fields (`string_package`, the
  dependency memos): `check_block_literals` is what changes the string-package flag. -/
  literals : Layered.Session.LiteralAdmission cur
  entry : EntryPhys cur
  /-- The taken store is selected at the context's generation (`take_package_store` runs `stage_store`), and the
  front calls after the take keep the context: `check_block_literals` changes only the string-package flag
  (`check_block_literals_spk`) and `reserved_recursor_names` interns names without inserting a row, so no spelling
  insertion refreshes it. -/
  tag : checks.generation = some cur.context.generation
  inputs : BlockStageSafeInputs cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) first
  denotes : DenotesBlockInputs cur inds.val ctors.val header b
  primary : BlockPrimaryFormersDenote cur (alloc.vec.Vec.deref inds) b
  primaryCount : inds.val.length = b.types.length
  /-- Clause 1 header: the shared universe parameters. -/
  params : first.params.val = b.params ∧ List.Forall₂ (DenotesName cur) first.d.params.val ps
  universes : ps.Nodup
  /-- `check_ind_metadata`: every former carries the block's parameter count, names and universe parameters. -/
  metadata : ∀ i ∈ inds.val, i.params = first.params ∧ i.all = header.names ∧ i.d.params = first.d.params
  /-- `check_ctor_params` (`inductive.rs:986-988`): every constructor carries the block's universe parameters and
  parameter count. -/
  ctorMetadata : ∀ c ∈ ctors.val, c.d.params = first.d.params ∧ c.params = first.params
  /-- `reserve_names` and `check_recursor_names`, in the ghost rows. -/
  fresh : BlockStageFresh g (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recnames.val
  /-- The same, in the model, up to anonymity, which only the successful insertion shows (`insert_arc` refuses handle
  0): the former, constructor and primary recursor names are fresh. -/
  freshModel : ∀ n ∈ inds.val.map (·.d.«name») ++ ctors.val.map (·.d.«name») ++ recnames.val,
    ∀ nm, DenotesName cur n nm → nm ≠ .anonymous → FreshName k.entries nm
  /-- `ordered_ctors` in the lowering: the constructor vector is family-major. -/
  order : CtorsFamilyMajor inds.val ctors.val
  /-- `reserved_recursor_names`: the primary recursor names are the formers' `.rec` names. -/
  recnames : recnames.val.length = b.types.length ∧
    ∀ j : Fin b.types.length, ∃ n, recnames.val[j.val]? = some n ∧
      DenotesName cur n (.str (b.types[j]).sig.name "rec")
  /-- `reject_block_nested_names`: no submitted name has the reserved root `_nested`. -/
  nestedFree : ∀ n ∈ inds.val.map (·.d.«name») ++ ctors.val.map (·.d.«name»),
    env.Environment.has_root cur.env n (toStr "_nested") = .ok false
  /-- `check_block_closed`. -/
  closed : (∀ i ∈ inds.val, TermClosed cur.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed cur.t c.d.ty)
  /-- `check_ctor_params` with `uniform`. -/
  uniform : ∀ syn : BlockSyn b, syn.universes = ps → UniformOccsOK b syn
  /-- The names `reserve_names` returned: exactly the submitted names, in range. -/
  used : ∀ n, used.Mem n ↔ n ∈ inds.val.map (·.d.«name») ++ ctors.val.map (·.d.«name»)

/-- Extraction unfolding of an accepted `checkBlockWithStoreReply` (`.Generated`, `inductive.rs:774-819`): the
front checks, `generate_nested`, the `used` extension over the generated rows, `install_inductive_metadata` and
`validate_all`, each with its equation. -/
theorem check_block_with_store_reply_accepted {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {checks checks' : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hcall : checkBlockWithStoreReply reply s checks inds ctors header .Generated = .ok (.Ok (), s', checks')) :
    ∃ (first : inductive.Ind) (recs : Slice inductive.Rec) (input1 input3 input4 input5 : parse.Input)
      (used used' : NameSet) (recnames : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl)
      (recursive reflexive : Bool) (nested : Usize) (result : U32) (idx : alloc.vec.Vec U32),
      inds.val[0]? = some first ∧ recs.val = List.nil ∧
      inductive.check_block_closed s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (.Ok ()) ∧
      inductive.check_block_literals s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (.Ok (), input1) ∧
      inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs = .ok (.Ok used) ∧
      inductive.check_ind_metadata (alloc.vec.Vec.deref inds) header.np (alloc.vec.Vec.deref header.ps)
        (alloc.vec.Vec.deref header.names) first.d.unsafe_ = .ok (.Ok ()) ∧
      inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref header.ps) header.np
        (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref header.levels) first.d.unsafe_ = .ok (.Ok ()) ∧
      inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
        .ok (.Ok ()) ∧
      inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, input3) ∧
      inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames) (alloc.vec.Vec.deref header.names)
        (alloc.vec.Vec.deref ctors) = .ok (.Ok ()) ∧
      generateNestedReply reply input3 checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated =
        .ok (.Ok (generated, recursive, reflexive, nested, result, idx), input4, checks') ∧
      (∀ n, used'.Mem n ↔ used.Mem n ∨ ∃ d ∈ generated.val, d.«name» = n) ∧
      inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive nested result
        (alloc.vec.Vec.deref idx) = .ok input5 ∧
      inductive.validate_all input5 used' = .ok (.Ok (), s') := by
  sorry

/-- m3-inductive §2.2 S0 (`inductive.rs:788-799`): the front checks of an accepted safe block, run on the package
store taken from the represented input `s₁`, establish the empty-stage invariant and the front facts of
`BlockFrontOut` (clause 1 header, freshness through `taken` with `blockFresh_of_freshName`, `UniformOccsOK`,
closedness, the reserved `_nested` root, the primary recursor names). -/
private theorem block_stage_front {s₁ s cur input1 : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {recs : Slice inductive.Rec}
    {used : NameSet} {recnames : alloc.vec.Vec U32}
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k)
    (htake : parse.Input.take_package_store s₁ = .ok (checks, s))
    (hwf : BlockInputsWF s₁ inds.val ctors.val) (hhdr : BlockHeaderWF s₁ header)
    (hden : DenotesBlockInputs s₁ inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hfirst : inds.val[0]? = some first) (hrecs : recs.val = List.nil)
    (hclosed : inductive.check_block_closed s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok (.Ok ()))
    (hlit : inductive.check_block_literals s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok (.Ok (), input1))
    (hreserve : inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs =
      .ok (.Ok used))
    (hmeta : inductive.check_ind_metadata (alloc.vec.Vec.deref inds) header.np (alloc.vec.Vec.deref header.ps)
      (alloc.vec.Vec.deref header.names) first.d.unsafe_ = .ok (.Ok ()))
    (hctorp : inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref header.ps)
      header.np (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref header.levels) first.d.unsafe_ =
      .ok (.Ok ()))
    (hnested : inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
      .ok (.Ok ()))
    (hrecn : inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, cur))
    (hcheckrec : inductive.check_recursor_names cur (alloc.vec.Vec.deref recnames)
      (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref ctors) = .ok (.Ok ())) :
    ∃ ps, BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks := by
  sorry

/-- m3-inductive §2.3 S1: when `may_have_nested` answers `false`, the discovery run of the nested route would create
no auxiliary for any catalogue of rows of `logical k.entries` (`ContainerCatalogueT`; its containers are rows the
physical screen sees through the stage invariant's row denotation), so the flat run is the nested run with an empty
registry. -/
private theorem block_stage_route_flat {s₁ cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {header : inductive.BlockHeader} {b : BlockDecl} {ps : List Model.Name}
    {seeds : List (List (DExpr SessionHead))}
    (hstage : BlockStageInv s₁ k g ctr List.nil cur checks)
    (hden : DenotesBlockInputs cur inds.val ctors.val header b)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hunivs : ∀ i₀ rest, inds.val = i₀ :: rest → List.Forall₂ (DenotesName cur) i₀.d.params.val ps)
    (hseeds : List.Forall₂ (fun (i : IndDecl) (ss : List (DExpr SessionHead)) =>
      List.Forall₂ (fun (c : CtorDecl) (seed : DExpr SessionHead) =>
        (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed) i.ctors ss)
      b.types seeds)
    (hmay : inductive.may_have_nested cur inds ctors .Generated = .ok false) :
    ∀ containers : List (Model.Name × ContainerAt SessionHead Model.Name),
      ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds →
      ReplaceQueueAt (fun hd => match hd with
          | .name n => (containers.find? (·.1 == n)).map Prod.snd
          | .priv _ => none)
        ((b.types.map (·.sig.name)).map SessionHead.name) SessionHead.priv sessionLitSupport
        b.params (ps.map RawUniv.param) List.nil seeds seeds List.nil := by
  sorry

/-- m3-inductive §2.1: the types of the safe formers and constructors of `rows` mention only safe rows of `rows`, the
model form of `SafeBlockRefs`. -/
def SafeRowRefs (rows : List Row) : Prop :=
  ∀ r ∈ rows, r.unsafeFlag = false → (r.kind.isFormer = true ∨ ∃ ind np nf, r.kind = .ctor ind np nf) →
    ∀ e, OpenTerm.toClosedDExpr r.type.toOpen = some e → ∀ n ∈ Model.DExpr.constNames e,
      ∃ r' ∈ rows, r'.name = n ∧ r'.unsafeFlag = false ∧ r'.partialFlag = false

/-- m3-inductive §2.1: `RepRows`' `SafeBlockRefs` read through the row denotation. -/
theorem rep_safe_row_refs {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) : SafeRowRefs (logical k.entries) := by
  sorry

/-- m3-inductive §2.1, the catalogue on either route: when every name the seeds mention is a block former or a safe
row of `logical k.entries` (the acceptance of the stage that checks the submitted constructors: S4 on the flat
route), the safe formers reachable from the seeds through `DExpr.constNames` and the constructors of rows already
taken, each with its siblings and constructor trees (`Model.Inv`'s rows), form a `ContainerCatalogueT`. -/
private theorem block_catalogue {k : Model.K} {b : BlockDecl} {seeds : List (List (DExpr SessionHead))}
    (hinv : Model.Inv k) (hrefs : SafeRowRefs (logical k.entries))
    (hfresh : ∀ n ∈ b.types.map (·.sig.name), n ∉ (logical k.entries).map (·.name))
    (hresolved : BlockSeedRefs (logical k.entries) b seeds) :
    ∃ containers, ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds := by
  sorry

/-- m3-inductive §2.4: an accepted `generate_nested` (either route) changes only the fields `BlockInputFrame`
names; the routes compose it with `BlockFrontOut.frame`. -/
theorem generate_nested_reply_frame {reply : env.Environment → DeclMapReply} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {idx : alloc.vec.Vec U32}
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : generateNestedReply reply input checks inds ctors recnames .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    BlockInputFrame input out := by
  sorry

/-- What a route (flat: S1, S2–S6; nested: S1, N1–N6) hands to S7 for an accepted `generate_nested` returning
`(generated, recursive, reflexive, nested, result, idx)` at `out`: the stage invariant over the provisional former
rows (S3's or N5's), the constructor rows and the generated rows; the denotation `rs` of the final rows
`install_inductive_metadata` will write, which is arena-only and so can be stated before the install; the witness
`syn` with the returned flags; the literal admission and dependency-table facts of `RepCaches` at `out`, carried
from S0 through generation; the layout; the freshness of the generated rows' names; the stage rows' names are not
the anonymous handle (their insertions succeeded, `insert_arc` refuses handle 0); the safe-row references of the new
former and constructor types (`SafeBlockRefs`, from S2's and S4's acceptance); the `BlockEv` fields at every
host of a reference-closed cone (§2.5); and the cone property of the rows (§2.9). -/
def BlockRouteOk (s₁ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (sp : List Model.Name)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (b : BlockDecl) (first : inductive.Ind)
    (generated : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (result : U32)
    (idx : alloc.vec.Vec U32) (out : parse.Input) (outStore : nbe.Store) : Prop :=
  ∃ (recStage : Bool) (syn : BlockSyn b) (rs : List Model.Row),
    BlockStageInv s₁ k g ctr
      (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) out outStore ∧
    BlockInputFrame s₁ out ∧ Layered.Session.LiteralAdmission out ∧ EntryPhys out ∧
    idx.val.length = inds.val.length ∧ result.val < arenaLen out.t.u.levels ∧
    (∀ lv ∈ idx.val, lv.val < arenaLen out.t.u.levels) ∧
    List.Forall₂ (DenotesRow out)
      (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rs ∧
    syn.recursive = recursive ∧ syn.reflexive = reflexive ∧ syn.registry.length = nested.val ∧
    BlockLayoutPos (logical k.entries) b syn rs ∧
    (∀ d ∈ generated.val, ∀ nm, DenotesName out d.«name» nm → FreshName k.entries nm) ∧
    (∀ d ∈ blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val, d.«name».val ≠ 0) ∧
    (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors), ∀ m, MentionsName out.t d.ty m →
      ∃ d', rowsAfter g.rows (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) m = some d' ∧
        d'.unsafe_ = false ∧ d'.«partial» = false) ∧
    BlockAtHosts k b sp rs (fun P ν =>
      Nonempty (BlockEv P (b.rename ν)
        ((syn.keep fun n => (coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
    RefsInCone sp k.entries (.inductive b.params b.types) rs

/-- The wrapper adds diagnostics to refused runs. On acceptance its call equations are those
of `generate_inner_calls` (m3-inductive §2.2, S2–S6). -/
private theorem block_flat_generate_accepted {cur out : parse.Input} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result : U32}
    {idx : alloc.vec.Vec U32}
    (h : inductive.generate cur checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore)) :
    inductive.generate_inner cur checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore) := by
  unfold inductive.generate at h
  obtain ⟨⟨r, cur', checks'⟩, hinner, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  change (do
    let r' ← core.result.Result.map_err
      inductive.generate.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
      r (cur', inds, ctors, recnames)
    Result.ok (r', cur', checks')) = _ at h
  obtain ⟨r', hmap, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  unfold core.result.Result.map_err at hmap
  cases r with
  | Ok val =>
    cases Result.ok_injective hmap
    exact hinner
  | Err err =>
    obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmap
    cases Result.ok_injective h

private theorem block_flat_input_frame {s cur out : parse.Input} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result : U32}
    {idx : alloc.vec.Vec U32}
    (hfront : BlockInputFrame s cur)
    (hmay : inductive.may_have_nested cur inds ctors .Generated = .ok false)
    (hgen : inductive.generate cur checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore)) :
    BlockInputFrame s out := by
  have hnested : generateNestedReply deviceReply cur checks inds ctors recnames .Generated =
      .ok (.Ok (generated, recursive, reflexive, 0#usize, result, idx), out, outStore) := by
    unfold generateNestedReply
    simp [hmay, hgen, bind_ok]
  have hframe := generate_nested_reply_frame deviceReply_arcReplyOK hnested
  unfold BlockInputFrame at hfront hframe ⊢
  rw [hframe, hfront]

private theorem flat_closed_dexpr {s : parse.Input} {e : U32} {t : Model.Term}
    (h : DenotesTerm s e t) (hclosed : TermClosed s.t e) :
    ∃ tr, t.toOpen.toClosedDExpr = some tr := by
  induction h with
  | bound | sort | const | natLit | strLit => exact ⟨_, rfl⟩
  | free hc =>
    obtain ⟨raw, hraw, hzero⟩ := hclosed
    have hr := RawTermDenotes.functional hraw (.free hc)
    subst raw
    simp [RawTerm.freeBound] at hzero
  | app hc _ _ ihf iha | pi hc _ _ ihf iha | lam hc _ _ ihf iha =>
    obtain ⟨raw, hraw, hzero⟩ := hclosed
    cases hraw <;> simp_all [RawTerm.freeBound, Model.Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind]
    all_goals
      obtain ⟨d, hd⟩ := ihf ⟨_, by assumption, hzero.1⟩
      obtain ⟨b, hb⟩ := iha ⟨_, by assumption, hzero.2⟩
      simp_all
  | letE hc _ _ _ ihA ihv ihb =>
    obtain ⟨raw, hraw, hzero⟩ := hclosed
    cases hraw <;> simp_all [RawTerm.freeBound, Model.Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind]
    all_goals
      obtain ⟨d, hd⟩ := ihA ⟨_, by assumption, by tauto⟩
      obtain ⟨v, hv⟩ := ihv ⟨_, by assumption, by tauto⟩
      obtain ⟨b, hb⟩ := ihb ⟨_, by assumption, by tauto⟩
      simp_all
  | proj hc _ _ ih =>
    obtain ⟨raw, hraw, hzero⟩ := hclosed
    cases hraw <;> simp_all [RawTerm.freeBound, Model.Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind]
    all_goals
      obtain ⟨d, hd⟩ := ih ⟨_, by assumption, hzero⟩
      simp_all

private theorem flat_seed_of_peels {s : parse.Input} {np : Nat} {e body : U32} {t : Model.Term}
    (hpeel : PeelsPis s.t.scope np e body) (h : DenotesTerm s e t)
    (hclosed : ∃ tr, t.toOpen.toClosedDExpr = some tr) :
    ∃ seed, (t.toOpen.toClosedDExpr.bind (DExpr.peelPis np)) = some seed := by
  induction hpeel generalizing t with
  | zero =>
    obtain ⟨tr, htr⟩ := hclosed
    exact ⟨tr, by simp [htr, DExpr.peelPis]⟩
  | succ hc _ ih =>
    cases h <;> simp_all [Model.Term.toOpen, OpenTerm.toClosedDExpr, Bind.bind,
      Option.bind_eq_some_iff, pure]
    all_goals grind [DExpr.peelPis]

private theorem flat_forall₂_choose {α β γ : Type} {xs : List α} {ys : List β}
    {R : α → β → Prop} {S : β → γ → Prop} (rel : List.Forall₂ R xs ys)
    (pick : ∀ x ∈ xs, ∀ y, R x y → ∃ z, S y z) : ∃ zs, List.Forall₂ S ys zs := by
  induction rel with
  | nil => exact ⟨List.nil, .nil⟩
  | cons hxy _ ih =>
    obtain ⟨z, hz⟩ := pick _ List.mem_cons_self _ hxy
    obtain ⟨zs, hzs⟩ := ih (fun x hx => pick x (List.mem_cons_of_mem _ hx))
    exact ⟨z :: zs, .cons hz hzs⟩

private theorem block_flat_seeds {s₁ cur : parse.Input} {checks : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {b : BlockDecl}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {first : inductive.Ind} {ps : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hmay : inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      .Generated = .ok false) :
    ∃ seeds, BlockSeeds b seeds := by
  have hfirst := hfront.inputs.2.1
  have hne : 0 < (alloc.vec.Vec.deref inds).val.length := (List.getElem?_eq_some_iff.mp hfirst).1
  have hfirst' : (alloc.vec.Vec.deref inds).val[0] = first :=
    Option.some.inj ((List.getElem?_eq_getElem hne).symm.trans hfirst)
  obtain ⟨_, _, _, _, _, _, _, hpeels⟩ :=
    may_have_nested_sound hfront.stage.phys hfront.inputs.1 hne hmay
  rw [hfirst', hfront.params.1] at hpeels
  unfold BlockSeeds
  obtain ⟨_, _, _, _, _, _, _, _, hsignature⟩ := hfront.denotes
  apply flat_forall₂_choose hsignature
  intro i _ model hfamily
  obtain ⟨_, _, _, _, _, _, _, _, hctors⟩ := hfamily
  apply flat_forall₂_choose hctors
  intro (c, ci) hc cd hcd
  have hc' : c ∈ ctors.val := List.mem_of_mem_filter (List.fst_mem_of_mem_zipIdx hc)
  obtain ⟨body, hpeeled, _⟩ := hpeels c (by simpa only [vec_deref_val] using hc')
  exact flat_seed_of_peels hpeeled hcd.1.2.2 (flat_closed_dexpr hcd.1.2.2 (hfront.closed.2 c hc'))

private theorem block_flat_roots {cur : parse.Input} {b : BlockDecl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {header : inductive.BlockHeader}
    {seeds : List (List (DExpr SessionHead))}
    (hden : DenotesBlockInputs cur inds.val ctors.val header b) (hseeds : BlockSeeds b seeds) :
    ∃ roots : BlockExpandedRoots b List.nil,
      roots.outss = seeds ∧ BlockStageRootsDenote roots cur inds ctors (fun _ => .anonymous) ∧
      BlockPrimaryRoots roots ∧
      BlockFlatCtorInputs cur roots inds ctors ∧
      ∀ j c, ((b.types[j.val]?).bind (·.ctors[c.val]?)).map (·.sig.type.toOpen) = some (roots.root j c) := by
  have hcount : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT seeds j.val := by
    intro j
    have hj : j.val < seeds.length := hseeds.length_eq ▸ j.isLt
    have h := forall₂_getElem hseeds j.val j.isLt hj
    simpa [ctorsOfT, List.getElem?_eq_getElem hj] using h.length_eq
  let primary (j : Fin (memberCountT b List.nil)) : Fin b.types.length := j.cast (Nat.add_zero _)
  let roots : BlockExpandedRoots b List.nil :=
    { outss := seeds
      arity := fun j => ((b.types[j]?).map (·.indices)).getD 0
      former := fun j => (b.types[primary j]).sig.type.toOpen
      root := fun j c => ((b.types[primary j]).ctors[c.cast (hcount (primary j)).symm]).sig.type.toOpen }
  obtain ⟨_, _, _, _, _, _, _, _, hsignature⟩ := hden
  have hl := hsignature.length_eq
  refine ⟨roots, rfl, ⟨by simpa [memberCountT] using hl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j
    have hi : j.val < inds.val.length := hl.symm ▸ (primary j).isLt
    let i := inds.val[j.val]'hi
    obtain ⟨hsig, _, _, _, _, _, harity, _, _⟩ :=
      forall₂_getElem hsignature j.val hi (primary j).isLt
    refine ⟨i, List.getElem?_eq_getElem hi, ?_, ?_, .name (b.types[primary j]).sig.name, ?_, hsig.1⟩
    · change i.indices.val = ((b.types[j.val]?).map (·.indices)).getD 0
      rw [List.getElem?_eq_getElem (show j.val < b.types.length from (primary j).isLt)]
      exact harity
    · simpa [i, roots, primary, OpenTerm.close_toOpen] using hsig.2.2
    · rw [memberHeadT, dif_pos (show j.val < b.types.length from (primary j).isLt)]
      rfl
  · intro j
    have hi : j.val < inds.val.length := hl.symm ▸ (primary j).isLt
    let i := inds.val[j.val]'hi
    have hc := (forall₂_getElem hsignature j.val hi (primary j).isLt).2.2.2.2.2.2.2.2
    refine ⟨i, List.getElem?_eq_getElem hi, ?_⟩
    change _ = ctorsOfT seeds j.val
    rw [← show _ = ctorsOfT seeds j.val from hcount (primary j)]
    simpa [i, primary] using hc.length_eq
  · intro j c
    have hi : j.val < inds.val.length := hl.symm ▸ (primary j).isLt
    let i := inds.val[j.val]'hi
    have hc := (forall₂_getElem hsignature j.val hi (primary j).isLt).2.2.2.2.2.2.2.2
    let cs := ctors.val.filter (·.induct == i.d.name)
    have hclen : cs.length = ctorsOfT seeds j.val := by
      rw [← show _ = ctorsOfT seeds j.val from hcount (primary j)]
      simpa [cs, i, primary] using hc.length_eq
    have hcL : c.val < cs.length := by rw [hclen]; exact c.isLt
    have hcR : c.val < (b.types[primary j]).ctors.length := by rw [hcount]; exact c.isLt
    have hz : c.val < cs.zipIdx.length := by simpa using hcL
    have hcs := (forall₂_getElem hc c.val hz hcR).1.2.2
    refine ⟨i, cs[c.val], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hcL, ?_⟩
    simpa [cs, i, roots, primary, OpenTerm.close_toOpen] using hcs
  · intro j
    rfl
  · intro j
    have hi : j.val < inds.val.length := hl.symm ▸ j.isLt
    let i := inds.val[j.val]'hi
    refine ⟨hcount j, fun c => ?_⟩
    have hctors := (forall₂_getElem hsignature j.val hi j.isLt).2.2.2.2.2.2.2.2
    let cs := ctors.val.filter (·.induct == i.d.name)
    have hlen : cs.length = (b.types[j]).ctors.length := by simpa [cs, i] using hctors.length_eq
    have hcz : c.val < cs.zipIdx.length := by
      rw [List.length_zipIdx, hlen]
      exact c.isLt
    have hcL : c.val < cs.length := by simpa using hcz
    obtain ⟨hsig, _, _, _, hindex, hparams, hfields, _⟩ :=
      forall₂_getElem hctors c.val hcz c.isLt
    refine ⟨i, cs[c.val], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hcL, ?_⟩
    simpa [cs, i] using And.intro hsig (And.intro hfields (And.intro hparams hindex))
  · intro j c
    have hc : c.val < (b.types[primary j]).ctors.length := (hcount (primary j)).symm ▸ c.isLt
    rw [List.getElem?_eq_getElem (show j.val < b.types.length from (primary j).isLt)]
    change (((some b.types[primary j]).bind (·.ctors[c.val]?)).map (·.sig.type.toOpen)) = _
    exact congrArg (Option.map (·.sig.type.toOpen)) (List.getElem?_eq_getElem hc)

private theorem block_flat_inputs_mono {a z : parse.Input} {ra rz : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    (ha : RepPhysFailed a ra) (hz : RepPhysFailed z rz) (hx : ArenasExtend a z)
    (h : BlockStageSafeInputs a inds ctors first) : BlockStageSafeInputs z inds ctors first := by
  have hn := arenaLen_le_of_extends ha.keys.tables.1 hz.keys.tables.1 hx.2.2.2.2.1
  have handle (d : env.Decl) (hd : DeclHandlesIn a.t d) : DeclHandlesIn z.t d :=
    envHandlesIn_mono_terms ha.terms.store.terms.store hz.terms.store.terms.store
      ha.terms.levels.mem hz.terms.levels.mem (rows := fun _ => some d)
      (fun _ _ he => (Option.some.inj he) ▸ hd) hx.1 d.name d rfl
  have named (d : env.Decl) (hd : DeclNamesIn (arenaLen a.env.names) d) :
      DeclNamesIn (arenaLen z.env.names) d :=
    envNamesIn_mono_names ha.keys.tables.1 hz.keys.tables.1 (rows := fun _ => some d)
      (fun _ _ he => (Option.some.inj he) ▸ hd) hx.2.1 d.name d rfl
  refine ⟨⟨?_, ?_⟩, h.2⟩
  · intro i hi
    have hc := h.1.1 i hi
    refine ⟨handle i.d hc.1, named i.d hc.2.1,
      fun n hn' => (hc.2.2.1 n hn').trans_le hn, fun n hn' => (hc.2.2.2 n hn').trans_le hn⟩
  · intro c hc
    have hd := h.1.2 c hc
    exact ⟨handle c.d hd.1, named c.d hd.2.1, hd.2.2.trans_le hn⟩

private theorem block_flat_primary_mono {a z : parse.Input} {b : BlockDecl}
    {inds : Slice inductive.Ind} (hx : ArenasExtend a z)
    (h : BlockPrimaryFormersDenote a inds b) : BlockPrimaryFormersDenote z inds b :=
  h.imp fun _ _ hd => ⟨hd.1.mono hx, hd.2.1, hd.2.2.1, hd.2.2.2.imp (fun _ _ hn => hn.mono hx)⟩

private theorem block_flat_roots_mono {a z : parse.Input} {b : BlockDecl}
    {roots : BlockExpandedRoots b List.nil} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} (hx : ArenasExtend a z)
    (h : BlockStageRootsDenote roots a inds ctors (fun _ => .anonymous)) :
    BlockStageRootsDenote roots z inds ctors (fun _ => .anonymous) := by
  refine ⟨h.1, ?_, h.2.2.1, ?_⟩
  · intro j
    obtain ⟨i, hi, ha, ht, head, hh, hn⟩ := h.2.1 j
    exact ⟨i, hi, ha, ht.mono hx, head, hh, hn.mono hx⟩
  · intro j c
    obtain ⟨i, d, hi, hd, ht⟩ := h.2.2.2 j c
    exact ⟨i, d, hi, hd, ht.mono hx⟩

private theorem block_flat_ctor_inputs_mono {a z : parse.Input} {b : BlockDecl}
    {roots : BlockExpandedRoots b List.nil} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    (hx : ArenasExtend a z) (h : BlockFlatCtorInputs a roots inds ctors) :
    BlockFlatCtorInputs z roots inds ctors := by
  intro j
  refine ⟨(h j).1, fun c => ?_⟩
  obtain ⟨i, raw, hi, hd, hsig, hmeta⟩ := (h j).2 c
  exact ⟨i, raw, hi, hd, hsig.mono hx, hmeta⟩

private theorem block_flat_params_mono {a z : parse.Input} {params : alloc.vec.Vec U32}
    {locals : alloc.vec.Vec (U32 × Option U32)} {P : List OpenBinderT} (hx : ArenasExtend a z)
    (h : BlockStageParams a (fun _ => .anonymous) params locals P) :
    BlockStageParams z (fun _ => .anonymous) params locals P :=
  h.imp fun _ _ hp => ⟨hp.1.mono hx, hp.2.imp (fun _ ht => ⟨ht.1, ht.2.mono hx⟩)⟩

/-- S0's gadget observation supplies the layout of the canonical gadgets before generation. -/
private theorem block_flat_front_gadgets {s₁ cur : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {checks : nbe.Store}
    (hrep : Rep s₁ k g ctr) (h : BlockStageInv s₁ k g ctr List.nil cur checks) :
    ∃ unary binary, BlockStageGadgets cur unary binary ∧ GadgetsOK (logical k.entries) unary binary := by
  sorry

private theorem block_param_bounds {s : parse.Input} {params : alloc.vec.Vec U32}
    {locals : alloc.vec.Vec (U32 × Option U32)} {P : List OpenBinderT} {priv : Nat → Model.Name}
    (hw : TermStoreWF s.t.scope) (h : BlockStageParams s priv params locals P) :
    ∀ p ∈ params.val, p.val < termLen s.t.scope := by
  intro p hp
  obtain ⟨_, den, _⟩ := Layered.Check.forall₂_mem_left h hp
  obtain ⟨_, raw⟩ := DenotesTerm.exists_raw den
  exact rawTermDenotes_lt hw raw

private theorem block_level_bound {s : parse.Input} {l : U32} {u : ULevel}
    (hw : ArenaWF s.t.u.levels) (h : DenotesLevel s l u) : l.val < arenaLen s.t.u.levels := by
  cases h <;> exact hw.some_lt ‹_›

/-- S2 allocates the parameter universes and checks the formers. Its caller transports the
submitted roots and the front's closedness over these local arena extensions. -/
private theorem block_flat_formers_arenas {s₁ cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks store spare : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {first : inductive.Ind} {t : term.Terms} {levels params idx : alloc.vec.Vec U32}
    {ck ck' : check.Checker} {res : U32}
    (hstage : BlockStageInv s₁ k g ctr List.nil cur checks)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hlevels : term.Terms.param_levels cur.t (alloc.vec.Vec.deref first.d.params) = .ok (levels, t))
    (hstore : parse.Input.stage_store { cur with t } checks cur.context = .ok (store, spare))
    (hstart : check.Checker.with_safety t cur.env cur.context store first.d.params false = .ok ck)
    (hrun : inductive.check_formers_and_domains ck inds ctors first.params (alloc.vec.Vec.new U32) =
      .ok (.Ok (res, idx), ck', params)) : ArenasExtend cur { cur with t := ck'.en.t } := by
  sorry

/-- S4's positive check and constructor insertion extend S4's entry arenas. S5 reads the
submitted roots and former result level there. -/
private theorem block_flat_ctors_arenas {s₁ cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {prev ck ck' : check.Checker} {store rest : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {params levels names : alloc.vec.Vec U32} {res : U32} {reflexive : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    (hstage : BlockStageInv s₁ k g ctr ds cur prev.en.s)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hlocals : LocalsIn prev.en.locals cur.t.scope)
    (hparamBounds : ∀ p ∈ params.val, p.val < termLen cur.t.scope)
    (hlevelBounds : ∀ l ∈ levels.val, l.val < arenaLen cur.t.u.levels)
    (hresultBounds : res.val < arenaLen cur.t.u.levels)
    (hstore : parse.Input.stage_store cur prev.en.s cur.context = .ok (store, rest))
    (hstart : check.Checker.continuing cur.t cur.env cur.context store first.d.params false
      prev.en.locals prev.en.local_binders = .ok ck)
    (hrun : inductive.check_ctors ck ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
      res (alloc.vec.Vec.deref names) .Positive = .ok (.Ok (reflexive, shapes), ck'))
    (hdeclare : inductive.declare_constructors { cur with t := ck'.en.t } ctors first.params =
      .ok (.Ok (), out)) : ArenasExtend cur out := by
  sorry

/-- S5's checker and optional elimination-universe allocation extend S5's entry arenas. S6
reads the submitted roots and the reserved primary recursor heads there. -/
private theorem block_flat_elim_arenas {s₁ cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {prev ck ck' : check.Checker} {store rest : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {params recps : alloc.vec.Vec U32} {res elim : U32} {t : term.Terms} {ev : env.Environment}
    {onlyProp : Bool}
    (hstage : BlockStageInv s₁ k g ctr ds cur prev.en.s)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hlocals : LocalsIn prev.en.locals cur.t.scope)
    (hparamBounds : ∀ p ∈ params.val, p.val < termLen cur.t.scope)
    (hresultBounds : res.val < arenaLen cur.t.u.levels)
    (hstore : parse.Input.stage_store cur prev.en.s cur.context = .ok (store, rest))
    (hstart : check.Checker.continuing cur.t cur.env cur.context store first.d.params false
      prev.en.locals prev.en.local_binders = .ok ck)
    (hrun : inductive.eliminates_only_into_prop ck inds ctors (alloc.vec.Vec.deref params) res =
      .ok (.Ok onlyProp, ck'))
    (huniv : (if onlyProp then Result.ok (ck'.en.t, cur.env, first.d.params, 0#u32) else do
          let (n, env') ← inductive.fresh_universe cur.env (alloc.vec.Vec.deref first.d.params)
          let recps' ← alloc.vec.Vec.insert first.d.params 0#usize n
          let (elim', t') ← term.Terms.level ck'.en.t (.Param n)
          Result.ok (t', env', recps', elim')) = .ok (t, ev, recps, elim)) :
    ArenasExtend cur { cur with t, env := ev } := by
  sorry


private theorem block_flat_k_value {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ck : check.Checker} {res : U32} {kFlag : Bool}
    (h : (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq ck.en.t res 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let c ← Slice.index_usize ctors 0#usize
              Result.ok (ck, decide (c.fields = 0#usize))
            else Result.ok (ck, false)
          else Result.ok (ck, false)
        else Result.ok (ck, false)) = .ok (ck, kFlag)) :
    (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq ck.en.t res 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let c ← Slice.index_usize ctors 0#usize
              Result.ok (decide (c.fields = 0#usize))
            else Result.ok false
          else Result.ok false
        else Result.ok false) = .ok kFlag := by
  by_cases hi : Slice.len inds = 1#usize
  · rw [if_pos hi] at h ⊢
    obtain ⟨z, hz, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    rw [hz, bind_ok]
    cases z with
    | false =>
      exact congrArg (fun x => Result.ok x.2) (Result.ok_injective h)
    | true =>
      simp only [↓reduceIte] at h ⊢
      by_cases hc : Slice.len ctors = 1#usize
      · rw [if_pos hc] at h ⊢
        obtain ⟨c, hc', h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        rw [hc', bind_ok]
        exact congrArg (fun x => Result.ok x.2) (Result.ok_injective h)
      · rw [if_neg hc] at h ⊢
        exact congrArg (fun x => Result.ok x.2) (Result.ok_injective h)
  · rw [if_neg hi] at h ⊢
    exact congrArg (fun x => Result.ok x.2) (Result.ok_injective h)

private theorem denotesRow_functional_of_nonquot {s : parse.Input} {raw : env.Decl} {a b : Model.Row}
    (nonquot : ∀ text, raw.kind ≠ .Quot text)
    (ha : DenotesRow s raw a) (hb : DenotesRow s raw b) : a = b := by
  have nameEq := DenotesName.functional ha.name hb.name
  have paramsEq := forall₂_functional (R := DenotesName s) (fun _ _ _ l r => DenotesName.functional l r) ha.params hb.params
  have typeEq := DenotesTerm.functional ha.type hb.type
  have unsafeEq := ha.unsafeEq.symm.trans hb.unsafeEq
  have partialEq := ha.partialEq.symm.trans hb.partialEq
  have kindEq : a.kind = b.kind := by
    have rulesDet : ∀ raw (a b : Model.Rule), DenotesRule s raw a → DenotesRule s raw b → a = b := by
      intro rawRule a b l r
      have ctor := DenotesName.functional l.1 r.1
      have fields := l.2.1.symm.trans r.2.1
      have rhs := DenotesTerm.functional l.2.2 r.2.2
      cases a
      cases b
      congr
    have l := ha.kind
    have r := hb.kind
    cases hraw : raw.kind <;> cases hl : a.kind <;> simp only [DenotesKind, hraw, hl] at l
    all_goals cases hr : b.kind <;> simp only [DenotesKind, hraw, hr] at r
    · rfl
    · rw [DenotesTerm.functional l.1 r.1, l.2.symm.trans r.2]
    · rfl
    · obtain ⟨lp, li, lc, lr, lf, ln, la, ll, lu⟩ := l
      obtain ⟨rp, ri, rc, rr, rf, rn, ra, rl, ru⟩ := r
      rw [lp.symm.trans rp, li.symm.trans ri,
        forall₂_functional (R := DenotesName s) (fun _ _ _ l r => DenotesName.functional l r) lc rc,
        lr.symm.trans rr, lf.symm.trans rf, ln.symm.trans rn,
        forall₂_functional (R := DenotesName s) (fun _ _ _ l r => DenotesName.functional l r) la ra,
        DenotesLevel.functional ll rl, DenotesLevel.functional lu ru]
    · rw [DenotesName.functional l.1 r.1, l.2.1.symm.trans r.2.1, l.2.2.symm.trans r.2.2]
    · obtain ⟨lp, li, lm, ln, ls, lk, ld⟩ := l
      obtain ⟨rp, ri, rm, rn, rs, rk, rd⟩ := r
      rw [lp.symm.trans rp, li.symm.trans ri, lm.symm.trans rm, ln.symm.trans rn,
        forall₂_functional rulesDet ls rs, lk.symm.trans rk, DenotesName.functional ld rd]
    · exact (nonquot _ hraw).elim
  cases a
  cases b
  congr

/-- Choose the final row denotations independently of the host. This lets the stage
readings quantify over the cone of these same rows. -/
private noncomputable def blockFlatRows (out : parse.Input) (ds : List env.Decl) : List Model.Row := by
  classical
  exact ds.filterMap fun d => if h : ∃ r, DenotesRow out d r then some (Classical.choose h) else none

private def blockFlatSyn {b : BlockDecl} {roots : BlockExpandedRoots b List.nil}
    (trees : BlockOpenedCtors roots) (pub : BlockPublicCtors b)
    (ps recUniverses unary binary : List Model.Name) (onlyProp kFlag recursive reflexive : Bool)
    (result elim : ULevel) (indexLevels : List ULevel)
    (containers : List (Model.Name × ContainerAt SessionHead Model.Name))
    (seeds : List (List (DExpr SessionHead))) (P : List OpenBinderT)
    (genP : List (OpenBinderH GenHead))
    (sorts : Fin (memberCountT b List.nil) → GenSortT (memberCountT b List.nil))
    (pkg : GeneratedPackageT) : BlockSyn b where
  universes := ps
  onlyProp := onlyProp
  recUniverses := recUniverses
  elim := elim
  kFlag := kFlag
  recursive := recursive
  reflexive := reflexive
  resultLevel := result
  indexLevels := indexLevels
  unaryGadgets := unary
  binaryGadgets := binary
  containers := containers
  seeds := seeds
  registry := []
  outss := roots.outss
  arity := roots.arity
  former := roots.former
  pubRoot := pub.root
  expandedRoot := roots.root
  P := P
  pubParams := pub.params
  pubFields := pub.fields
  pubRet := pub.ret
  ctorParams := trees.params
  fields := trees.fields
  unannotated := trees.unannotated
  ret := trees.ret
  exits := trees.exits
  args := trees.args
  tails := trees.tails
  genP := genP
  genSorts := sorts
  restored := pkg

private def blockFlatGroups (rows : List Model.Row) : GroupPartition rows List.nil where
  ngroups := 0
  groupOf := Fin.elim0
  groupNested := Fin.elim0
  groupSibs := Fin.elim0
  groupLevels := Fin.elim0
  groupParams := Fin.elim0
  entriesOK := fun a => Fin.elim0 a
  occ := fun a => Fin.elim0 a
  whole := fun a => Fin.elim0 a
  complete := fun g => Fin.elim0 g

/-- S2–S6 preserve the entry-level invariants for the dependency memos and literal admissions. A marked constant stays
declared because the stage invariants at entry and exit give the physical rows (`RepPhysFailed.envRows`) and arena
growth, so no mark rests on a stale `dense_decls` entry that `insert_arc` clears. -/
private theorem block_flat_entry_post {s₁ cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result : U32}
    {idx : alloc.vec.Vec U32}
    (hmid : BlockStageInv s₁ k g ctr List.nil cur checks)
    (hpost : BlockStageInv s₁ k g ctr ds out outStore)
    (hentry : EntryPhys cur) (hlit : Layered.Session.LiteralAdmission cur)
    (hgen : inductive.generate cur checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore)) :
    EntryPhys out ∧ Layered.Session.LiteralAdmission out := by
  sorry

/-- S6's output grows the arenas of the elimination stage, where the composition has interpreted
the result level and the reserve's names. -/
private theorem block_flat_generate_arenas {s₁ cur out : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks outStore store spare : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {recps levels : alloc.vec.Vec U32} {elim : U32} {kFlag : Bool}
    {generated without : alloc.vec.Vec env.Decl}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {ck ck' : check.Checker} {declared checked : parse.Input} {checkedStore : nbe.Store}
    (hmid : BlockStageInv s₁ k g ctr ds cur checks)
    (hpost : BlockStageInv s₁ k g ctr (ds ++ generated.val) out outStore)
    (hstore : parse.Input.stage_store cur checks cur.context = .ok (store, spare))
    (hstart : check.Checker.with_safety cur.t cur.env cur.context store recps false = .ok ck)
    (hrun : inductive.recursor_declarations ck inds ctors (alloc.vec.Vec.deref shapes) recnames
      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kFlag elim = .ok (.Ok generated, ck'))
    (hwithout : inductive.without_rules (alloc.vec.Vec.deref generated) = .ok without)
    (hdeclare : inductive.declare { cur with t := ck'.en.t } (alloc.vec.Vec.deref without) =
      .ok (.Ok (), declared))
    (hcheck : inductive.check_computation_rules declared ck'.en.s (alloc.vec.Vec.deref generated) =
      .ok (.Ok (), checked, checkedStore))
    (hinstall : inductive.install_rules checked checkedStore (alloc.vec.Vec.deref generated) =
      .ok (out, outStore)) :
    ArenasExtend cur out := by
  sorry

private theorem block_flat_header_levels {s₁ cur : parse.Input} {checks : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {b : BlockDecl}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {first : inductive.Ind} {ps : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks) :
    b.types ≠ [] ∧
    (∀ i ∈ b.types, i.unsafeFlag = false ∧ i.sig.params = ps ∧
      ∀ c ∈ i.ctors, c.unsafeFlag = false ∧ c.sig.params = ps) := by
  have hsig := hfront.denotes.2.2.2.2.2.2.2.2
  have hlen := hsig.length_eq
  have hnonempty : b.types ≠ [] := by
    intro he
    exact hfront.denotes.1 (List.length_eq_zero_iff.mp (by simpa [he] using hlen))
  have funNames {xs : List U32} {l r : List Model.Name}
      (hl : List.Forall₂ (DenotesName cur) xs l) (hr : List.Forall₂ (DenotesName cur) xs r) :
      l = r := by
    induction hl generalizing r with
    | nil => cases hr; rfl
    | cons h _ ih =>
      cases hr with
      | cons h' ht => rw [DenotesName.functional h h', ih ht]
  refine ⟨hnonempty, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi
  subst i
  have hj' : j.val < inds.val.length := hlen.symm ▸ j.isLt
  have hraw := List.getElem_mem (l := inds.val) (n := j.val) hj'
  have hf := forall₂_getElem hsig j.val hj' j.isLt
  have hflags := hfront.inputs.2.2.1 _ (by simpa only [vec_deref_val] using hraw)
  have he := (hfront.metadata _ hraw).2.2
  have hp := funNames hf.1.2.1 (he.symm ▸ hfront.params.2)
  simp only [List.get_eq_getElem]
  refine ⟨hf.2.2.2.2.2.2.2.1.symm.trans hflags.1, hp, ?_⟩
  intro c hc
  obtain ⟨x, hx⟩ := List.mem_iff_get.mp hc
  subst c
  simp only [List.get_eq_getElem]
  have hcs := hf.2.2.2.2.2.2.2.2
  have hx' : x.val < (ctors.val.filter (·.induct == inds.val[j.val].d.name)).zipIdx.length :=
    hcs.length_eq.symm ▸ x.isLt
  have hcx := forall₂_getElem hcs x.val hx' x.isLt
  simp only [List.getElem_zipIdx] at hcx
  have hmem : (ctors.val.filter (·.induct == inds.val[j.val].d.name))[x.val]'(by simpa using hx') ∈
      ctors.val := (List.mem_filter.mp (List.getElem_mem _)).1
  have hflags' := hfront.inputs.2.2.2 _ (by simpa only [vec_deref_val] using hmem)
  have hparams : (b.types[j]).ctors[x].sig.params = ps := by
    exact funNames hcx.1.2.1 ((hfront.ctorMetadata _ hmem).1.symm ▸ hfront.params.2)
  exact ⟨hcx.2.2.2.2.2.2.2.symm.trans hflags'.1, hparams⟩

private def blockFlatFinalRaw (first : inductive.Ind) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) (generated : alloc.vec.Vec env.Decl)
    (recursive reflexive : Bool) (res : U32) (idx : alloc.vec.Vec U32) : List env.Decl :=
  blockFinalFormerRows inds.val recursive reflexive 0#usize res idx.val ++
    blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val

private def blockFlatStageRaw (first : inductive.Ind) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) (names : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl)
    (recursive : Bool) (res : U32) (idx : alloc.vec.Vec U32) : List env.Decl :=
  blockFormerRows first (alloc.vec.Vec.deref inds) names recursive res idx ++
    blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val

/-- S6 installs the primary recursors in the order of the reserved names. The successful S3,
S4 and S6 insertions collectively certify that these handles are nonzero and distinct from
the former and constructor handles. -/
private theorem block_flat_inserted_names {cur out : parse.Input} {checks outStore : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {res : U32}
    {idx : alloc.vec.Vec U32}
    (hgen : inductive.generate cur checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, res, idx), out, outStore))
    (hcount : recnames.val.length = inds.val.length) :
    generated.val.map (·.name) = recnames.val ∧
    ∀ n ∈ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name) ++ recnames.val, n.val ≠ 0 := by
  sorry

/-- The ordered row receipts needed at assembly. The former kinds here use the final metadata
that S7 will write, interpreted over S6's output arenas. -/
private structure BlockFlatRowsPost (out : parse.Input) (raw : List env.Decl)
    (b : BlockDecl) (recursive reflexive : Bool) (res : ULevel) (idx : List ULevel)
    (pkg : GeneratedPackageT) : Prop where
  denotes : List.Forall₂ (DenotesRow out) raw (blockFlatRows out raw)
  names : (blockFlatRows out raw).map (·.name) =
    (b.types.map (·.sig.name)) ++
      (b.types.flatMap fun i => i.ctors.map (·.sig.name)) ++
      (b.types.map fun i => Lean.Name.str i.sig.name "rec")
  distinct : ((blockFlatRows out raw).map (·.name)).Nodup
  flags : ∀ r ∈ blockFlatRows out raw, r.unsafeFlag = false ∧ r.partialFlag = false
  count : (blockFlatRows out raw).length = b.types.length + totalCtorsT b + memberCountT b List.nil
  formers : ∀ j : Fin b.types.length, ∃ r, (blockFlatRows out raw)[j.val]? = some r ∧
    SigEq (b.types[j]).sig r ∧ ∃ lev, idx[j.val]? = some lev ∧
      r.kind = .former b.params (b.types[j]).indices ((b.types[j]).ctors.map (·.sig.name))
        recursive reflexive 0 (b.types.map (·.sig.name)) res lev
  ctors : List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Model.Row) =>
    SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields)
    (b.types.flatMap fun i => i.ctors.map (i, ·))
    (((blockFlatRows out raw).drop b.types.length).take (totalCtorsT b))
  package : InstalledPackageT (blockFlatRows out raw) b.types.length (totalCtorsT b) pkg

/-- S6's installed rows must be read back in layout order. S3 describes the provisional former
kinds before S7's metadata update, S4 checks constructor shapes, and S6 relates the concrete
recursor vector to the generated member views. The installed formers, constructors and recursors
have unique denotations by `denotesRow_functional_of_nonquot`, so `blockFlatRows` reads each row
independently of the choice of its denotation witness. -/
private theorem block_flat_installed_rows {s₁ cur out : parse.Input} {checks outStore : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {b : BlockDecl} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {first : inductive.Ind} {ps : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet} {generated : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {res : U32} {idx : alloc.vec.Vec U32}
    {result : ULevel} {indexLevels : List ULevel} {views : List GeneratedMemberG} {pkg : GeneratedPackageT}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hpost : BlockStageInv s₁ k g ctr (blockFlatStageRaw first inds ctors header.names generated recursive res idx)
      out outStore)
    (hext : ArenasExtend cur out)
    (hcount : idx.val.length = inds.val.length)
    (hres : DenotesLevel out res result) (hidx : List.Forall₂ (DenotesLevel out) idx.val indexLevels)
    (hnames : generated.val.map (·.name) = recnames.val)
    (hgenerated : List.Forall₂ (DenotesGeneratedMember out (GenHead.close (fun _ => .anonymous)))
      generated.val views)
    (hpkg : views.mapM GeneratedMemberG.toMemberT? = some pkg) (hlevels : BlockPackageLevels pkg) :
    BlockFlatRowsPost out (blockFlatFinalRaw first inds ctors generated recursive reflexive res idx)
      b recursive reflexive result indexLevels pkg := by
  sorry

/-- The written former and constructor references checked in S2 and S4 are safe. The
generated types and rules of S6 are covered by the block's dependency cone. The entry `Rep` supplies the backward row
reading, so a name the dependency walk reaches through an old declaration's type or body is a row of the model. -/
private theorem block_flat_reference_post {s₁ cur out : parse.Input} {checks outStore : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {b : BlockDecl} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet} {generated : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {res : U32} {idx : alloc.vec.Vec U32} {rs : List Model.Row}
    (hrep : Rep s₁ k g ctr)
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hgen : inductive.generate cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) = .ok (.Ok (generated, recursive, reflexive, res, idx), out, outStore))
    (hpost : BlockStageInv s₁ k g ctr (blockFlatStageRaw first inds ctors header.names generated recursive res idx)
      out outStore)
    (hrows : List.Forall₂ (DenotesRow out) (blockFlatFinalRaw first inds ctors generated recursive reflexive res idx) rs) :
    (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive 0#usize res idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors), ∀ m, MentionsName out.t d.ty m →
      ∃ d', rowsAfter g.rows (blockFlatStageRaw first inds ctors header.names generated recursive res idx) m = some d' ∧
        d'.unsafe_ = false ∧ d'.«partial» = false) ∧
    RefsInCone sp k.entries (.inductive b.params b.types) rs := by
  sorry

private theorem block_flat_primary_fresh {s₁ cur : parse.Input} {checks : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {b : BlockDecl} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {first : inductive.Ind} {ps : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks) :
    ∀ n ∈ b.types.map (·.sig.name), n ∉ (logical k.entries).map (·.name) := by
  intro n hn hrn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  obtain ⟨r, hr, hname⟩ := List.mem_map.mp hrn
  have hrall : r ∈ Model.allRows k.entries := (List.mem_filter.mp hr).1
  have hforward : RepRowsForward cur k g := by
    simpa [rowsAfter] using hfront.stage.rowsForward
  obtain ⟨n, raw, hrow, hden⟩ := hforward r hrall
  have hsig := hfront.denotes.2.2.2.2.2.2.2.2
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
  have hj : j.val < inds.val.length := hfront.primaryCount.symm ▸ j.isLt
  have hd := (forall₂_getElem hsig j.val hj j.isLt).1.1
  have hlookup := hfront.stage.phys.envRows.names n raw (by simpa [rowsAfter] using hrow)
  have hk := DenotesName.inj hfront.stage.phys.keys hd (hname ▸ hden.name)
  have hn : inds.val[j.val].d.name ∈
      (alloc.vec.Vec.deref inds).val.map (·.d.name) ++
        (alloc.vec.Vec.deref ctors).val.map (·.d.name) ++ recnames.val := by
    simp only [vec_deref_val, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨_, List.getElem_mem _, rfl⟩)
  have hf := hfront.fresh.2 _ hn
  rw [hk, hlookup, hrow] at hf
  cases hf

private theorem block_flat_private_names (forbidden : List Model.Name) :
    ∃ priv : Nat → Model.Name, Function.Injective priv ∧ ∀ a, priv a ∉ forbidden := by
  have hbound : ∃ bound : Nat, ∀ j : Nat, Lean.Name.num .anonymous j ∈ forbidden → j < bound := by
    induction forbidden with
    | nil => exact ⟨0, by simp⟩
    | cons hd tl ih =>
      obtain ⟨bound, hbound⟩ := ih
      cases hd with
      | anonymous =>
        exact ⟨bound, fun j h => hbound j ((List.mem_cons.mp h).resolve_left (by intro h; cases h))⟩
      | str _ _ =>
        exact ⟨bound, fun j h => hbound j ((List.mem_cons.mp h).resolve_left (by intro h; cases h))⟩
      | num _ n =>
        refine ⟨max bound (n + 1), fun j h => ?_⟩
        rcases List.mem_cons.mp h with h | h
        · have hj := (Lean.Name.num.inj h).2
          omega
        · have := hbound j h
          omega
  obtain ⟨bound, hb⟩ := hbound
  exact ⟨fun a => .num .anonymous (bound + a),
    (fun _ _ h => Nat.add_left_cancel (Lean.Name.num.inj h).2),
    fun a h => (Nat.not_lt_of_ge (Nat.le_add_right bound a)) (hb _ h)⟩

open Leap.SessionTheory (FormerEv CtorEv PubCtorEv teleTake teleAt)

private theorem block_flat_open_pi_rename {ν : Renaming} {n : Nat} {t : OpenTerm}
    {ds : List OpenTerm} (h : openPiDoms n t = some ds) :
    openPiDoms n (t.rename ν) = some (ds.map (OpenTerm.rename ν)) ∧
    ∀ q ∈ ds, ∀ m ∈ q.allNames, m ∈ t.allNames := by
  induction n generalizing t ds with
  | zero =>
    simp [openPiDoms] at h
    subst ds
    simp [openPiDoms]
  | succ n ih =>
    cases t <;> simp only [openPiDoms, Option.map_eq_some_iff, reduceCtorEq] at h
    rename_i A B
    obtain ⟨ds, hd, rfl⟩ := h
    obtain ⟨hr, hnames⟩ := ih hd
    refine ⟨?_, ?_⟩
    · change Option.map (OpenTerm.rename ν A :: ·) (openPiDoms n (OpenTerm.rename ν B)) = _
      rw [hr]
      rfl
    · intro q hq m hm
      simp only [OpenTermH.allNames, List.mem_append]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl hm
      · exact Or.inr (hnames q hq m hm)

/-- In S4's public readings, the written domains come from the submitted constructor root,
so their names are in the cone seed. A gadget occurring in such a domain survives
`BlockSyn.keep`. -/
private theorem block_flat_public_domains_at_host {host : Pred} {ν : Renaming}
    {b : BlockDecl} {k : Model.K} {sp : List Model.Name} {rs : List Model.Row}
    {ps unary binary : List Model.Name} {pub : BlockPublicCtors b}
    {hps : ps.Nodup} {priv : Nat → Model.Name}
    {fe : FormerEv host.E ps.length (memberCountT b List.nil)}
    {hi : Function.Injective (blockPublicNames b ν)}
    {hf : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none}
    {pubCtor : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → PubCtorEv fe j}
    (hroot : ∀ j c, pub.root j c = (b.types[j]).ctors[c].sig.type)
    (hgadgets : GadgetsOK (logical k.entries) unary binary)
    (hread : BlockPublicReadings host ν ps unary binary pub hps priv fe hi hf pubCtor) :
    let keep := fun n => (coneClosed sp k.entries (.inductive b.params b.types) rs).contains n
    let ρpub := axRoles host.ρ (fun j : Fin b.types.length => fe.A (Fin.castAdd 0 j))
      (blockPublicNames b ν) hi hf b.types.length (Nat.le_refl _)
    ∀ j c, ∃ doms, openPiDoms (b.params + (pubCtor j c).nf) ((pub.root j c).rename ν).toOpen = some doms ∧
      ∀ x : Fin (pubCtor j c).nf, ∃ (hx : b.params + x.val < doms.length) (u : OpenTerm),
        UnannotatesT ((unary.filter keep).map ν.f) ((binary.filter keep).map ν.f)
          (doms[b.params + x.val]'hx) u ∧
        let Γ := fe.paramsUp b.types.length ++ teleTake (pubCtor j c).Wu x x.isLt.le
        CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx Γ) (fun _ => none)
          (u.close priv) (teleAt (pubCtor j c).Wu x) := by
  intro keep ρpub j c
  obtain ⟨doms, hdoms, hreads⟩ := hread.2 j c
  obtain ⟨hrename, hnames⟩ := block_flat_open_pi_rename (ν := ν) hdoms
  have hkeep {ns : List Model.Name}
      (hns : ∀ n ∈ ns, ∃ r ∈ logical k.entries, r.name = n ∧ True) :
      ∀ n ∈ ns, n ∈ coneReach sp k.entries (.inductive b.params b.types) rs → keep n = true := by
    intro n hn hr
    obtain ⟨r, hr', rfl, _⟩ := hns n hn
    exact List.contains_iff_mem.mpr (mem_coneClosed_of_row_mem_coneReach hr' hr)
  have hkeepU := hkeep (fun n hn => let ⟨r, hr, hname, _⟩ := hgadgets.1 n hn; ⟨r, hr, hname, trivial⟩)
  have hkeepB := hkeep (fun n hn => let ⟨r, hr, hname, _⟩ := hgadgets.2 n hn; ⟨r, hr, hname, trivial⟩)
  refine ⟨doms.map (OpenTerm.rename ν), ?_, fun x => ?_⟩
  · rw [← openTerm_rename_toOpen]
    exact hrename
  obtain ⟨hx, u, hu, htu⟩ := hreads x
  have hreach : ∀ n ∈ (doms[b.params + x.val]'hx).allNames,
      n ∈ coneReach sp k.entries (.inductive b.params b.types) rs := by
    intro n hn
    have hr := hnames _ (List.getElem_mem hx) n hn
    rw [hroot, openTerm_allNames_toOpen] at hr
    apply coneReach_seed
    apply List.mem_append_left
    apply List.mem_append_left
    simp only [Decl.mentions, List.mem_flatMap, List.mem_append]
    refine ⟨b.types[j], List.getElem_mem _, Or.inr ?_⟩
    exact ⟨(b.types[j]).ctors[c], List.getElem_mem _, hr⟩
  obtain ⟨_, hUn⟩ := unannotatesT_prune_rename (ν := ν) hkeepU hkeepB hu hreach
  refine ⟨by simpa only [List.length_map] using hx, u.rename ν, ?_, htu⟩
  simpa only [List.getElem_map] using hUn

private def flatCastFormer {host : Pred} {ls p q : Nat} (h : q = p)
    (fe : FormerEv host.E ls (p + 0)) : FormerEv host.E ls (q + 0) where
  np := fe.np
  params := fe.params
  nidx := fun j => fe.nidx (j.cast (congrArg (· + 0) h))
  indices := fun j => fe.indices (j.cast (congrArg (· + 0) h))
  level := fe.level
  A := fun j => fe.A (j.cast (congrArg (· + 0) h))
  uA := fun j => fe.uA (j.cast (congrArg (· + 0) h))
  params_wf := fe.params_wf
  indices_wf := fun j => fe.indices_wf (j.cast (congrArg (· + 0) h))
  A_typed := fun j => fe.A_typed (j.cast (congrArg (· + 0) h))
  A_conv := fun j => fe.A_conv (j.cast (congrArg (· + 0) h))

private def flatCastCtor {host : Pred} {ls p q : Nat} (h : q = p)
    {fe : FormerEv host.E ls (p + 0)} {j : Fin (q + 0)}
    (ev : CtorEv (p := p) (r := 0) fe (j.cast (congrArg (· + 0) h))) :
    CtorEv (p := q) (r := 0) (flatCastFormer h fe) j := by
  cases h
  exact ev

private def flatCastPublicCtor {host : Pred} {ls p q : Nat} (h : q = p)
    {fe : FormerEv host.E ls (p + 0)} {j : Fin q}
    (ev : PubCtorEv (p := p) (r := 0) fe (j.cast h)) :
    PubCtorEv (p := q) (r := 0) (flatCastFormer h fe) j := by
  cases h
  exact ev

private theorem flatCastCtor_nf {host : Pred} {ls p q : Nat} (h : q = p)
    {fe : FormerEv host.E ls (p + 0)} {j : Fin (q + 0)}
    (ev : CtorEv (p := p) (r := 0) fe (j.cast (congrArg (· + 0) h))) : (flatCastCtor h ev).nf = ev.nf := by
  cases h
  rfl

private theorem flatCastPublicCtor_nf {host : Pred} {ls p q : Nat} (h : q = p)
    {fe : FormerEv host.E ls (p + 0)} {j : Fin q}
    (ev : PubCtorEv (p := p) (r := 0) fe (j.cast h)) : (flatCastPublicCtor h ev).nf = ev.nf := by
  cases h
  rfl

private theorem block_flat_support_rename (ν : Renaming) (fs : List OpenBinderT) (g : Nat) :
    supportFinsT (fs.map (OpenBinderT.rename ν)) g = supportFinsT fs g := by
  have hDirect (i : Nat) : directSupportT (fs.map (OpenBinderT.rename ν)) i = directSupportT fs i := by
    unfold directSupportT
    apply List.filter_congr
    intro j _
    simp only [List.getElem?_map]
    rcases fs[j]? with - | ⟨x, d⟩ <;> rcases fs[i]? with - | ⟨y, e⟩ <;>
      simp only [Option.map_none, Option.map_some, OpenBinderT.rename, OpenTerm.rename, openTermH_freeIn_mapHead]
  have hSupport : ∀ i, supportOfT (fs.map (OpenBinderT.rename ν)) i = supportOfT fs i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [supportOfT, supportOfT]
      congr 2
      have hAttach {xs ys : List Nat} (he : xs = ys)
          (f : {x // x ∈ xs} → List Nat) (f' : {x // x ∈ ys} → List Nat)
          (hf : ∀ x : {x // x ∈ xs}, f x = f' ⟨x.val, he ▸ x.property⟩) :
          xs.attach.flatMap f = ys.attach.flatMap f' := by
        cases he
        exact List.flatMap_congr fun x _ => hf x
      apply hAttach (hDirect i)
      intro j
      exact congrArg (j.val :: ·) (ih j.val (mem_directSupportT j.property))
  simp only [supportFinsT, hSupport]

private theorem flatCastCtor_u {host : Pred} {ls p q : Nat} (h : q = p)
    {fe : FormerEv host.E ls (p + 0)} {j : Fin (q + 0)}
    (ev : CtorEv (p := p) (r := 0) fe (j.cast (congrArg (· + 0) h)))
    (f : Fin (flatCastCtor (host := host) h ev).nf) :
    (flatCastCtor (host := host) h ev).u f = ev.u (f.cast (flatCastCtor_nf (host := host) h ev)) := by
  cases h
  rfl

private theorem block_flat_cast_ctor_root {host : Pred} {ps : List Model.Name} {hps : ps.Nodup}
    {p q : Nat} (h : q = p) {fe : FormerEv host.E ps.length (p + 0)}
    (names : Fin (p + 0) → Model.Name) (names' : Fin (q + 0) → Model.Name)
    (hNames : ∀ i, names' i = names (i.cast (congrArg (· + 0) h)))
    (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none)
    (hi' : Function.Injective names') (hf' : ∀ j, host.ρ.coord (names' j) = none)
    {j : Fin (q + 0)} (ev : CtorEv (p := p) (r := 0) fe (j.cast (congrArg (· + 0) h))) {t : Model.Term}
    (ht : CertReads fe.expEnv (axRoles host.ρ fe.A names hi hf (p + 0) (Nat.le_refl _)) ps hps
      .nil (fun _ => none) t ev.ty) :
    CertReads (flatCastFormer (host := host) h fe).expEnv
      (axRoles host.ρ (flatCastFormer (host := host) h fe).A names' hi' hf' (q + 0) (Nat.le_refl _))
      ps hps .nil (fun _ => none) t (flatCastCtor (host := host) h ev).ty := by
  cases h
  have hn : names' = names := funext hNames
  subst names'
  exact ht

private theorem block_flat_cast_pub_root {host : Pred} {ps : List Model.Name} {hps : ps.Nodup}
    {p q : Nat} (h : q = p) {fe : FormerEv host.E ps.length (p + 0)}
    (names : Fin p → Model.Name) (names' : Fin q → Model.Name)
    (hNames : ∀ i, names' i = names (i.cast h))
    (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none)
    (hi' : Function.Injective names') (hf' : ∀ j, host.ρ.coord (names' j) = none)
    {j : Fin q} (ev : PubCtorEv (p := p) (r := 0) fe (j.cast h)) {t : Model.Term}
    (ht : CertReads fe.pubEnv (axRoles host.ρ (fun j => fe.A (Fin.castAdd 0 j)) names hi hf p (Nat.le_refl _))
      ps hps .nil (fun _ => none) t ev.ty) :
    CertReads (flatCastFormer (host := host) h fe).pubEnv
      (axRoles host.ρ (fun j => (flatCastFormer (host := host) h fe).A (Fin.castAdd 0 j)) names' hi' hf' q
        (Nat.le_refl _)) ps hps .nil (fun _ => none) t (flatCastPublicCtor (host := host) h ev).ty := by
  cases h
  have hn : names' = names := funext hNames
  subst names'
  exact ht

private theorem block_flat_cast_ctor_fact {host : Pred} {ls p q : Nat} (h : q = p)
    {fe : FormerEv host.E ls (p + 0)}
    (names : Fin (p + 0) → Model.Name) (names' : Fin (q + 0) → Model.Name)
    (hNames : ∀ i, names' i = names (i.cast (congrArg (· + 0) h)))
    (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none)
    (hi' : Function.Injective names') (hf' : ∀ j, host.ρ.coord (names' j) = none)
    {j : Fin (q + 0)} (ev : CtorEv (p := p) (r := 0) fe (j.cast (congrArg (· + 0) h)))
    (claim : ∀ n (fe : FormerEv host.E ls (n + 0)) (j : Fin (n + 0)),
      CtorEv (p := n) (r := 0) fe j →
      (names : Fin (n + 0) → Model.Name) →
      Function.Injective names → (∀ j, host.ρ.coord (names j) = none) → Prop)
    (ht : claim p fe (j.cast (congrArg (· + 0) h)) ev names hi hf) :
    claim q (flatCastFormer (host := host) h fe) j (flatCastCtor (host := host) h ev) names' hi' hf' := by
  cases h
  have hn : names' = names := funext hNames
  subst names'
  exact ht

private theorem block_flat_cast_pub_fact {host : Pred} {ls p q : Nat} (h : q = p)
    {fe : FormerEv host.E ls (p + 0)}
    (names : Fin p → Model.Name) (names' : Fin q → Model.Name)
    (hNames : ∀ i, names' i = names (i.cast h))
    (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none)
    (hi' : Function.Injective names') (hf' : ∀ j, host.ρ.coord (names' j) = none)
    {j : Fin q} (ev : PubCtorEv (p := p) (r := 0) fe (j.cast h))
    (claim : ∀ n (fe : FormerEv host.E ls (n + 0)) (j : Fin n),
      PubCtorEv (p := n) (r := 0) fe j →
      (names : Fin n → Model.Name) →
      Function.Injective names → (∀ j, host.ρ.coord (names j) = none) → Prop)
    (ht : claim p fe (j.cast h) ev names hi hf) :
    claim q (flatCastFormer (host := host) h fe) j (flatCastPublicCtor (host := host) h ev) names' hi' hf' := by
  cases h
  have hn : names' = names := funext hNames
  subst names'
  exact ht

open Leap.SessionTheory (SupportEv SupportTyped supportThin supportField supportTele supportTeleW Qualifies)

private structure FlatSupportData (host : Pred) (ps : List Model.Name) (hps : ps.Nodup)
    {p : Nat} {fe : FormerEv host.E ps.length (p + 0)} {j : Fin p}
    (ec : CtorEv (p := p) (r := 0) fe (Fin.castAdd 0 j))
    (pc : PubCtorEv (p := p) (r := 0) fe j) (hnf : pc.nf = ec.nf)
    (L : (g : Fin ec.nf) → List (Fin g.val))
    (ids : List Nat) (ef pf : List OpenBinderT) (priv : Nat → Model.Name)
    (en : Fin (p + 0) → Model.Name) (pn : Fin p → Model.Name)
    (hei : Function.Injective en) (hpi : Function.Injective pn)
    (hef : ∀ j, host.ρ.coord (en j) = none) (hpf : ∀ j, host.ρ.coord (pn j) = none) where
  support : ∀ g, SupportEv fe ec pc hnf L g
  inc : ∀ (g : Fin ec.nf) (i : Fin (L g).length),
    Fin (fe.np + (L (supportField fe g ((L g).get i))).length) → Fin (fe.np + i)
  inc_eq : ∀ g i v, (supportThin (np := fe.np) (L g) i.val i.isLt.le (inc g i v)).val =
    (supportThin (np := fe.np) (L (supportField fe g ((L g).get i))) _ (Nat.le_refl _) v).val
  typed : ∀ g, SupportTyped fe support inc g
  read : ∀ g,
    let ρexp := axRoles host.ρ fe.A en hei hef (p + 0) (Nat.le_refl _)
    let ρpub := axRoles host.ρ (fun j => fe.A (Fin.castAdd 0 j)) pn hpi hpf p (Nat.le_refl _)
    let exIds := (L g).filterMap fun i => (ef[i.val]?).map Prod.fst
    let pubIds := (L g).filterMap fun i => (pf[i.val]?).map Prod.fst
    (∃ id dom, ef[g.val]? = some (id, dom) ∧
      let Γ := fe.paramsUp (p + 0) ++ supportTele fe support inc g
      CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ)
        (localMapT (ids ++ exIds) (fe.np + (L g).length))
        (OpenTerm.close priv dom) (support g).dom) ∧
    ∃ id dom, pf[g.val]? = some (id, dom) ∧
      let Γ := fe.paramsUp p ++ supportTeleW fe support inc g
      CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx Γ)
        (localMapT (ids ++ pubIds) (fe.np + (L g).length))
        (OpenTerm.close priv dom) (support g).domW

private def flatCastSupportData {host : Pred} {ps : List Model.Name} {hps : ps.Nodup}
    {p q : Nat} (h : q = p) {fe : FormerEv host.E ps.length (p + 0)} {j : Fin q}
    {ec : CtorEv (p := p) (r := 0) fe (Fin.castAdd 0 (j.cast h))}
    {pc : PubCtorEv (p := p) (r := 0) fe (j.cast h)}
    {nf : pc.nf = ec.nf} {nf' : (flatCastPublicCtor (host := host) h pc).nf = (flatCastCtor (host := host) h
      (j := Fin.castAdd 0 j) ec).nf}
    {L : (g : Nat) → List (Fin g)} {ids : List Nat} {ef pf : List OpenBinderT} {priv : Nat → Model.Name}
    {en : Fin (p + 0) → Model.Name} {pn : Fin p → Model.Name}
    {en' : Fin (q + 0) → Model.Name} {pn' : Fin q → Model.Name}
    (enEq : ∀ i, en' i = en (i.cast (congrArg (· + 0) h)))
    (pnEq : ∀ i, pn' i = pn (i.cast h))
    {hei : Function.Injective en} {hpi : Function.Injective pn}
    {hef : ∀ j, host.ρ.coord (en j) = none} {hpf : ∀ j, host.ρ.coord (pn j) = none}
    {hei' : Function.Injective en'} {hpi' : Function.Injective pn'}
    {hef' : ∀ j, host.ρ.coord (en' j) = none} {hpf' : ∀ j, host.ρ.coord (pn' j) = none}
    (data : FlatSupportData host ps hps ec pc nf (fun x => L x.val) ids ef pf priv en pn hei hpi hef hpf) :
    FlatSupportData host ps hps (flatCastCtor (host := host) h (j := Fin.castAdd 0 j) ec)
      (flatCastPublicCtor (host := host) h pc) nf' (fun x => L x.val) ids ef pf priv en' pn' hei' hpi' hef' hpf' := by
  cases h
  have he : en' = en := funext enEq
  have hp : pn' = pn := funext pnEq
  subst en' pn'
  exact data

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in/-- m3-inductive §2.2 flat route (S1 `false`, then S2–S6 through `generate`): composes `block_stage_route_flat`,
`block_stage_formers`, `block_stage_declare_formers`, `block_stage_ctors`, `block_stage_elimination` and
`block_stage_generate`, with the public constructor fields of `syn` taken from S4 and the catalogue from S4's
acceptance (§2.1). -/
private theorem block_route_flat {s₁ cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks outStore : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result : U32} {idx : alloc.vec.Vec U32}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hmay : inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok false)
    (hgen : inductive.generate cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) = .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore)) :
    BlockRouteOk s₁ k g ctr sp inds ctors header b first generated recursive reflexive 0#usize result idx
      out outStore := by
  obtain ⟨t, i, univs, levels, params, locals1, binders1, locals2, binders2, names, shapes, onlyProp,
    kFlag, recPs, elim, p1, ck1, end1, t2, checks1, before2, p2, ck2, end2, t4, checks2, before3,
    p3, ck3, end3, t6, checks3, t7, e7, p4, ck4, end4, t9, checks4, depCtx, known, without,
    declared, checked, rulesChecks, hi, hUnivs, hNames, hl1, hb1, hl2, hb2, hLevels, hStart1,
    hRun1, hParts1, hRecursive, hDeclare2, hStart2, hRun2, hParts2, hDeclare3, hStart3, hRun3,
    hK, hParts3, hUniv, hStart4, hRun4, hParts4, hDepCtx, hKnown, hDeps, hWithout, hDeclare4,
    hRules, hInstall⟩ := generate_inner_calls (block_flat_generate_accepted hgen)
  have heFirst : i = first := by
    have hi' := Layered.Nbe.slice_index_usize_eq hi
    have hf := hfront.inputs.2.1
    change (alloc.vec.Vec.deref inds).val[0]? = some i at hi'
    rw [hi'] at hf
    exact Option.some.inj hf
  subst i
  have hSafe : first.d.unsafe_ = false := hfront.inputs.2.2.1 _ (List.mem_of_getElem? hfront.inputs.2.1) |>.1
  have hNames' : names.val = inds.val.map (·.d.name) := by simpa only [vec_deref_val] using hNames
  have hn : names = header.names :=
    alloc.vec.Vec.ext _ _ (hNames'.trans hfront.denotes.2.2.1.symm)
  subst names
  subst univs locals1 binders1 locals2 binders2
  simp only [check.Checker.into_parts] at hParts1 hParts2 hParts3 hParts4
  rcases Result.ok_injective hParts1 with ⟨⟩
  rcases Result.ok_injective hParts2 with ⟨⟩
  rcases Result.ok_injective hParts3 with ⟨⟩
  rcases Result.ok_injective hParts4 with ⟨⟩
  rw [p1.ctx_eq, hSafe] at hStart1
  rw [p2.ctx_eq, hSafe] at hStart2
  rw [p3.ctx_eq, hSafe] at hStart3
  rw [p4.ctx_eq, hSafe] at hStart4
  have hSel1 := p1.selectStore
  have hSel2 := p2.selectStore
  have hSel3 := p3.selectStore
  have hSel4 := p4.selectStore
  rw [p1.ctx_eq] at hSel1
  rw [p2.ctx_eq] at hSel2
  rw [p3.ctx_eq] at hSel3
  rw [p4.ctx_eq] at hSel4
  have hDepCtx' := input_context_eq hDepCtx
  rw [hDepCtx'] at hKnown
  have hk := block_flat_k_value hK
  obtain ⟨seeds, hSeeds⟩ := block_flat_seeds hfront hmay
  obtain ⟨roots, hOutss, hRoots, hRootsPrimary, hFlatInputs, hFlat⟩ :=
    block_flat_roots (inds := alloc.vec.Vec.deref inds) (ctors := alloc.vec.Vec.deref ctors)
      (by simpa only [vec_deref_val] using hfront.denotes) hSeeds
  obtain ⟨unary, binary, hGadgets, hGadgetsOK⟩ := block_flat_front_gadgets hrep hfront.stage
  let raw := blockFlatFinalRaw first inds ctors generated recursive reflexive result idx
  let rs := blockFlatRows out raw
  have hAbsent : BlockFormerAbsent g (alloc.vec.Vec.deref inds) := by
    intro i hi
    apply hfront.fresh.2 i.d.name
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, hi, rfl⟩))))
  obtain ⟨hS2, hLocals2, hEnv2, hCtx2, hTag2, hLv2, hGad2, _, hResBound, hIdxBound, ⟨G1, Δ1, hInv1⟩,
    res, indices, P, binders, hRes, hIndices, hIndicesLen, hIdxLen, hRootsFields, hPCount, hPOrder,
    hParams2, hFormersOpen, hReads2⟩ :=
    block_stage_formers (mode := .outer) (rs := rs) (Q := True) hsp hfront.stage hinv hfront.inputs hrep.2.2.2.1 hAbsent
      (by simpa only [vec_deref_val] using hfront.closed.1) hfront.primary
      hRoots hRootsPrimary (fun empty => (empty rfl).elim) (fun _ empty => (empty rfl).elim)
      hGadgets hfront.params hfront.universes hLevels hSel1 hStart1 hRun1
  have hPNodup : (P.map Prod.fst).Nodup := hPOrder.imp Nat.ne_of_lt
  have hExt2 := block_flat_formers_arenas hfront.stage hfront.inputs hLevels hSel1 hStart1 hRun1
  have hInputs2 := block_flat_inputs_mono hfront.stage.phys hS2.phys hExt2 hfront.inputs
  have hPrimary2 := block_flat_primary_mono hExt2 hfront.primary
  have hRoots2 := block_flat_roots_mono hExt2 hRoots
  have hClosed2 : ∀ i ∈ (alloc.vec.Vec.deref inds).val, TermClosed end1.en.t i.d.ty :=
    fun i hi => termClosed_mono (hfront.closed.1 i (by simpa only [vec_deref_val] using hi)) hExt2.2.2.1
  obtain ⟨hS3, hProgress3, hExt3, hDistinct, hRetained1, hLv3, hGad3, heads, formerRows,
    hHeads, hFormerRows, hFormerMeta⟩ :=
    block_stage_declare_formers (mode := .outer) hS2 hTag2 hInv1 ⟨rfl, hEnv2, hCtx2⟩ hLv2 hGad2
      hInputs2 hClosed2 hPrimary2 hRoots2 hNames hIdxLen hResBound hIdxBound hRecursive hDeclare2
  have hExt23 := hExt2.trans hExt3
  have hInputs3 := block_flat_inputs_mono hfront.stage.phys hS3.phys hExt23 hfront.inputs
  have hRoots3 := block_flat_roots_mono hExt23 hRoots
  have hFlat3 := block_flat_ctor_inputs_mono hExt23 hFlatInputs
  have hClosedCtors3 : ∀ c ∈ (alloc.vec.Vec.deref ctors).val, TermClosed before2.t c.d.ty :=
    fun c hc => termClosed_mono (hfront.closed.2 c (by simpa only [vec_deref_val] using hc)) hExt23.2.2.1
  have hTag1 : end1.en.s.generation = some end1.en.context.generation := by rw [hCtx2]; exact hTag2
  have termLe3 : termLen end1.en.t.scope ≤ termLen before2.t.scope :=
    (terms_prefix_lens hS2.phys.terms hS3.phys.terms hExt3.1).1
  have hLocals3 : LocalsIn end1.en.locals before2.t.scope := by
    intro p hp
    obtain ⟨hty, hval⟩ := hLocals2 p hp
    exact ⟨hty.trans_le termLe3, fun v hv => (hval v hv).trans_le termLe3⟩
  have hParams3 := block_flat_params_mono hExt3 hParams2
  have hRes3 := hRes.mono hExt3
  have hLevels3 : ∀ l ∈ levels.val, l.val < arenaLen before2.t.u.levels := by
    intro l mem
    obtain ⟨_, den⟩ := Layered.Check.forall₂_mem_left hLv3 mem
    exact block_level_bound hS3.phys.terms.levels.mem den
  obtain ⟨hS4, hEnv4, hCtx4, hTag4, ⟨G2, Δ2, hInv2, hRetained2⟩, hProgress4, hLv4, hGad4,
    hParams4, hLocals4, hRefs4, trees, hTreesIf, hOrdinary, hShapes, hCounts, hReads4, hPublic4⟩ :=
    block_stage_ctors (mode := .outer) (rs := rs) (Q := True) hsp hS3 hTag1 hInv1 hinv hInputs3 hClosedCtors3 hRoots3
      hrep.2.2.2.1 hAbsent (fun empty => (empty rfl).elim)
      (fun empty => (empty rfl).elim) (fun _ empty => (empty rfl).elim) hDistinct
      hRetained1 hLv3 hGad3 hRecursive hDeclare2 (by simpa only [vec_deref_val] using hNames') (fun _ => hFlat3) (fun _ => hFlat)
      hParams3 hLocals3 ⟨hPCount, hPOrder⟩ hfront.params.1
      (hfront.params.2.imp fun _ _ h => h.mono hExt23) hRes3 hfront.universes
      hSel2 hStart2 hRun2 hDeclare3
  have hAuxFree : BlockPublicCtorAuxFree b List.nil (fun _ => .anonymous) := by
    intro i hi c hc a
    exact Fin.elim0 a
  have hTrees := hTreesIf trivial hAuxFree
  have hExt4 := block_flat_ctors_arenas hS3 hInputs3 hLocals3
    (block_param_bounds hS3.phys.terms.store.terms.store hParams3) hLevels3
    (block_level_bound hS3.phys.terms.levels.mem hRes3) hSel2 hStart2 hRun2 hDeclare3
  have hExt234 := hExt23.trans hExt4
  have hInputs4 := block_flat_inputs_mono hfront.stage.phys hS4.phys hExt234 hfront.inputs
  have hRoots4 := block_flat_roots_mono hExt234 hRoots
  have hTag2' : end2.en.s.generation = some end2.en.context.generation := by rw [hCtx4]; exact hTag4
  have hRes4 := hRes3.mono hExt4
  obtain ⟨hS5, hTag5, hLv5, hGad5, hKFlag, ⟨recUniverses, elimLevel, hRecPs, hElim, hRecUnivs⟩,
    hReads5⟩ :=
    block_stage_elimination (mode := .outer) (rs := rs) hsp hS4 hinv hTag2' hInv2 hInputs4 hRoots4 hTrees
      hCounts hParams4 hLocals4 hRetained2 hLv4 hGad4 (hfront.params.2.imp fun _ _ h => h.mono hExt234)
      hfront.universes hRes4 hSel3 hStart3 hRun3 hk hUniv
  have hExt5 := block_flat_elim_arenas hS4 hInputs4 hLocals4
    (block_param_bounds hS4.phys.terms.store.terms.store hParams4)
    (block_level_bound hS4.phys.terms.levels.mem hRes4) hSel3 hStart3 hRun3 hUniv
  have hExt2345 := hExt234.trans hExt5
  have hInputs5 := block_flat_inputs_mono hfront.stage.phys hS5.phys hExt2345 hfront.inputs
  have hRoots5 := block_flat_roots_mono hExt2345 hRoots
  have hResolve : (∀ n, GenHead.close (fun _ => .anonymous) (.name n) = n) ∧
      (∀ a, GenHead.close (fun _ => .anonymous) (.privFam a) = .anonymous) ∧
      (∀ j : Fin b.types.length, ∃ n, (alloc.vec.Vec.deref recnames).val[j.val]? = some n ∧
        DenotesName { before3 with t := t7, env := e7 } n (.str (b.types[j]).sig.name "rec")) := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun j => ?_⟩
    obtain ⟨n, hn, hd⟩ := hfront.recnames.2 j
    exact ⟨n, by simpa only [vec_deref_val] using hn, hd.mono hExt2345⟩
  obtain ⟨hS6, genP, sorts, hGenerator, hGenerated, hPackage, hReads6⟩ :=
    block_stage_generate (mode := .outer) (rs := rs) (recnames := alloc.vec.Vec.deref recnames)
      (resolve := GenHead.close (fun _ => .anonymous)) (result := res)
      hfront.universes hsp hS5 hTag5 hInputs5 hRoots5 hTrees (hShapes.mono hExt5) hLv5 hGad5 hRecPs hElim
      ⟨hResolve.1, hResolve.2.1, hResolve.2.2, (fun a => Fin.elim0 a), fun a => Fin.elim0 a⟩
      hSel4 hStart4 hRun4 hKnown hDeps hWithout hDeclare4 hRules hInstall
  have hExt6 := block_flat_generate_arenas hS5 hS6 hSel4 hStart4 hRun4 hWithout hDeclare4 hRules hInstall
  have hExtAll := hExt2345.trans hExt6
  have hExtFromS2 := hExt3.trans (hExt4.trans (hExt5.trans hExt6))
  obtain ⟨hGeneratedNames, hNonzero⟩ :=
    block_flat_inserted_names hgen (by simpa only [vec_deref_val, hfront.primaryCount] using hfront.recnames.1)
  have hGenNames : generated.val.map (·.name) = recnames.val := by
    simpa only [vec_deref_val] using hGeneratedNames
  have hIndexTake : idx.val.take b.types.length = idx.val :=
    List.take_of_length_le (by rw [hIdxLen, vec_deref_val, hfront.primaryCount])
  have hIndicesFinal : List.Forall₂ (DenotesLevel out) idx.val indices := by
    rw [← hIndexTake]
    exact hIndices.imp fun _ _ h => h.mono hExtFromS2
  obtain ⟨pkg, hPkg, hPackageLevels⟩ := hPackage rfl
  have hRow := block_flat_installed_rows (reflexive := reflexive) hfront hS6 hExtAll
    (by simpa only [vec_deref_val] using hIdxLen) (hRes.mono hExtFromS2)
    hIndicesFinal hGenNames hGenerated hPkg hPackageLevels
  have hRef := block_flat_reference_post hrep hfront hinv hsp hgen hS6 hRow.denotes
  obtain ⟨hEntry, hLit⟩ := block_flat_entry_post hfront.stage hS6 hfront.entry hfront.literals hgen
  obtain ⟨containers, hCatalogue⟩ :=
    block_catalogue hinv (rep_safe_row_refs hrep) (block_flat_primary_fresh hfront) (hRefs4 rfl seeds hSeeds)
  have hUniformNames (i₀ : inductive.Ind) (tail : List inductive.Ind)
      (he : (alloc.vec.Vec.deref inds).val = i₀ :: tail) :
      List.Forall₂ (DenotesName cur) i₀.d.params.val ps := by
    have hh := hfront.inputs.2.1
    rw [he] at hh
    cases Option.some.inj hh
    exact hfront.params.2
  have hQueue := block_stage_route_flat hfront.stage
    (by simpa only [vec_deref_val] using hfront.denotes)
    hfront.inputs.1 hUniformNames hSeeds hmay containers hCatalogue
  obtain ⟨pub, dims, hPub, hPubEq, hReadsPub⟩ := hPublic4 rfl
  let syn := blockFlatSyn trees pub ps recUniverses unary binary onlyProp kFlag recursive reflexive
    res elimLevel indices containers seeds P genP sorts pkg
  have hGroups : GroupOrderOK (logical k.entries) b syn :=
    ⟨blockFlatGroups _, Fin.elim0, (fun g => Fin.elim0 g), fun a => Fin.elim0 a⟩
  have hZero : ZeroCheckNestedOK (logical k.entries) b syn :=
    ⟨blockFlatGroups _, Fin.elim0, fun h => False.elim (h.1 rfl)⟩
  have hGenRestore : GenRestoreOK (logical k.entries) b syn rs := by
    dsimp only [syn, blockFlatSyn]
    refine ⟨(fun a => Fin.elim0 a), (fun a => Fin.elim0 a), ?_, ?_, _, ?_, hPkg, hRow.package⟩
    · intro j
      obtain ⟨hf, hr, hsort, hct, hctor⟩ := hGenerator.1 j
      refine ⟨hf, hr, hsort, hct, fun c gc hc => ?_⟩
      obtain ⟨hcn, hgc⟩ := hctor c gc hc
      refine ⟨hcn, ?_⟩
      simp only [famHead]
      convert hgc using 2
      all_goals
        first
        | rfl
        | (congr 1; funext x
           cases he : trees.exits j c x with
           | ordinary => simp only [he]
           | recursive t idx => cases t <;> simp only [he] <;> rfl)
    · convert hGenerator.2 using 1
      congr 1
      funext j c g
      by_cases hc : c.val < ctorsOfT roots.outss j.val
      · rw [dite_eq_left hc, dite_eq_left hc]
        by_cases hg : g.val < (trees.fields j ⟨c.val, hc⟩).length
        · rw [dite_eq_left hg, dite_eq_left hg]
          cases he : trees.exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ <;> simp only [he]
        · rw [dite_eq_right hg, dite_eq_right hg]
      · rw [dite_eq_right hc, dite_eq_right hc]
    · rfl
  obtain ⟨hNotEmpty, hSigFlags⟩ := block_flat_header_levels hfront
  have hLayout : BlockLayoutPos (logical k.entries) b syn rs := by
    refine ⟨hNotEmpty, hSigFlags, hfront.universes, hRecUnivs, hIndicesLen,
      (fun hr => ⟨rfl, hOrdinary hr⟩), hKFlag, hRow.distinct, hRow.flags, hRow.count, hRow.formers,
      hRow.ctors, hGadgetsOK, hCatalogue, hSeeds, ?_, ?_, hRootsFields, (fun a => Fin.elim0 a),
      hPub.1, (fun j c => ⟨fun _ => hFlat j c, fun h => False.elim (h rfl)⟩),
      hPCount, hPNodup, hPub.2, hTrees.1, hTrees.2.1, hTrees.2.2, hGenRestore,
      hfront.uniform syn rfl, hGroups, hZero⟩
    · change ReplaceQueueAt (fun hd => match hd with
        | .name n => (containers.find? (·.1 == n)).map Prod.snd
        | .priv _ => none)
        ((b.types.map (·.sig.name)).map SessionHead.name) SessionHead.priv sessionLitSupport
        b.params (ps.map RawUniv.param) List.nil seeds roots.outss List.nil
      rw [hOutss]
      exact hQueue
    · simpa only [syn, blockFlatSyn, hOutss, memberCountT, List.length_nil, Nat.add_zero] using hSeeds.length_eq.symm
  have hFresh : ∀ d ∈ generated.val, ∀ nm, DenotesName out d.name nm → FreshName k.entries nm := by
    intro d hd nm hnm
    have hmem : d.name ∈ recnames.val := hGenNames ▸ List.mem_map_of_mem hd
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    let j' : Fin b.types.length := j.cast hfront.recnames.1
    obtain ⟨n, hn, hdn⟩ := hfront.recnames.2 j'
    have hhn : recnames.val[j'.val]? = some d.name := by
      simpa only [j', Fin.val_cast, List.get_eq_getElem, List.getElem?_eq_getElem j.isLt] using congrArg some hj
    have he := Option.some.inj (hn.symm.trans hhn)
    have hnm' := DenotesName.functional hnm ((he ▸ hdn).mono hExtAll)
    subst nm
    exact hfront.freshModel _ (List.mem_append_right _ hmem) _ (he ▸ hdn) (by intro h; cases h)
  have hNamesIn : ∀ d ∈ blockFlatStageRaw first inds ctors header.names generated recursive result idx,
      d.name.val ≠ 0 := by
    intro d hd
    apply hNonzero d.name
    simp only [blockFlatStageRaw, blockFormerRows, blockCtorRows, List.mem_append, List.mem_map] at hd
    rcases hd with (⟨⟨i, l⟩, hil, rfl⟩ | ⟨c, hc, rfl⟩) | hd
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (List.of_mem_zip hil).1))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc))
    · exact List.mem_append_right _ (hGeneratedNames ▸ List.mem_map_of_mem hd)
  have hLevelGrow := arenaLen_le_of_extends hS2.phys.terms.levels.mem hS6.phys.terms.levels.mem
    hExtFromS2.2.2.2.1
  refine ⟨recursive, syn, rs, hS6, block_flat_input_frame hfront.frame hmay hgen, hLit, hEntry,
    (by simpa only [vec_deref_val] using hIdxLen), hResBound.trans_le hLevelGrow,
    (fun lv hlv => (hIdxBound lv hlv).trans_le hLevelGrow), hRow.denotes,
    rfl, rfl, rfl, hLayout, hFresh, hNamesIn, hRef.1, ?_, hRef.2⟩
  intro closed host ν hHost hStable hFreshHost
  let synHost := ((syn.keep fun n => (coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν)
  have hTransport : BlockLayoutPos host.rows (b.rename ν) synHost (rs.map (·.rename ν)) :=
    blockLayoutPos_hosts hLayout host ν hHost hStable
  have hHostNames : ∀ n ∈ blockRowNames (b.rename ν) synHost, n ∉ host.rows.map (·.name) := by
    intro n hn
    rw [← blockRowNames_eq_rs_map hTransport, List.map_map] at hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    exact hFreshHost r hr
  have hPrimNd : (b.types.map (·.sig.name)).Nodup := by
    have h := hRow.distinct
    rw [hRow.names] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  obtain ⟨priv, hPrivInj, hPrivFresh⟩ :=
    block_flat_private_names (host.rows.map (·.name) ++ blockRowNames (b.rename ν) synHost)
  have hPubInj : Function.Injective (blockPublicNames b ν) := ν.inj.comp (primNamesFn_inj hPrimNd)
  have hPubFree : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none := by
    intro j
    apply coord_none_of_not_mem_rows
    apply hHostNames
    have hj : j.val < (b.rename ν).types.length := by simpa [BlockDecl.rename] using j.isLt
    have hh := primNamesFn_mem_blockRowNames (b.rename ν) synHost ⟨j.val, hj⟩
    simpa [primNamesFn, blockPublicNames, BlockDecl.rename, IndDecl.rename, Signature.rename] using hh
  have hExpInj : Function.Injective (blockHostNames b (List.nil : Registry).length ν priv) := by
    intro i j h
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        exact congrArg (Fin.castAdd _) (hPubInj (by simpa only [blockHostNames, blockPublicNames, Fin.append_left] using h))
      | right a => exact Fin.elim0 a
    | right a => exact Fin.elim0 a
  have hExpFree : ∀ j, host.ρ.coord (blockHostNames b (List.nil : Registry).length ν priv j) = none := by
    intro j
    cases j using Fin.addCases with
    | left j => simpa only [blockHostNames, blockPublicNames, Fin.append_left] using hPubFree j
    | right a => exact Fin.elim0 a
  obtain ⟨fe, hReadFormer, _⟩ := (hReads2 trivial) closed host ν hHost hStable hFreshHost priv
  obtain ⟨expCtor, dimExp, hReadExpanded⟩ :=
    (hReads4 trivial hAuxFree) closed host ν hHost hStable hFreshHost priv fe hReadFormer hExpInj hExpFree
  obtain ⟨pubCtor, dimPub, hReadPublic⟩ :=
    hReadsPub closed host ν hHost hStable hFreshHost priv fe hReadFormer hPubInj hPubFree
  have hnfs : ∀ j c, (pubCtor j c).nf = (expCtor (Fin.castAdd _ j) (c.cast (dims j))).nf := by
    intro j c
    rw [dimPub, dimExp, (hPubEq j c).2.1]
  obtain ⟨hElimination, hSupport⟩ :=
    hReads5 closed host ν hHost hStable hFreshHost priv fe hReadFormer hExpInj hExpFree expCtor dimExp hReadExpanded
  have hReadSupport := hSupport rfl pub dims (fun j c => (hPubEq j c).2.1)
    hPubInj hPubFree pubCtor hReadPublic hnfs
  have hReadBinders := hReads6 closed host ν hHost hStable hFreshHost priv fe hReadFormer
  have hReadPublicPruned :=
    block_flat_public_domains_at_host (k := k) (sp := sp) (rs := rs) hPub.1 hGadgetsOK hReadPublic
  have hLen : (b.rename ν).types.length = b.types.length := by simp [BlockDecl.rename]
  have hCtors (j : Nat) : ctorsOfT synHost.outss j = ctorsOfT roots.outss j := by
    change ctorsOfT (roots.outss.map (·.map (DExpr.rename ν))) j = _
    exact ctorsOfT_map roots.outss (DExpr.rename ν) j
  have hPubCtors (j : Fin (b.rename ν).types.length) :
      ((b.rename ν).types[j]).ctors.length = (b.types[j.cast hLen]).ctors.length := by
    change ((b.types.map (IndDecl.rename ν))[j.val]).ctors.length = (b.types[j.val]).ctors.length
    simp [IndDecl.rename]
  have hPrimNdHost : ((b.rename ν).types.map (·.sig.name)).Nodup := by
    simpa [BlockDecl.rename, IndDecl.rename, Signature.rename, List.map_map, Function.comp_def] using
      hPrimNd.map ν.inj
  let feHost : FormerEv host.E synHost.universes.length ((b.rename ν).types.length + synHost.registry.length) :=
    flatCastFormer (host := host) hLen fe
  let expHost (j : Fin (memberCountT (b.rename ν) synHost.registry)) (c : Fin (ctorsOfT synHost.outss j.val)) :
      CtorEv feHost j :=
    flatCastCtor (host := host) hLen (expCtor (j.cast (congrArg (· + 0) hLen)) (c.cast (hCtors j.val)))
  let pubHost (j : Fin (b.rename ν).types.length) (c : Fin ((b.rename ν).types[j]).ctors.length) :
      PubCtorEv feHost j :=
    flatCastPublicCtor (host := host) hLen (pubCtor (j.cast hLen) (c.cast (hPubCtors j)))
  have dimExpHost (j : Fin (memberCountT (b.rename ν) synHost.registry))
      (c : Fin (ctorsOfT synHost.outss j.val)) :
      (expHost j c).nf = (synHost.fields j c).length := by
    change (flatCastCtor (host := host) hLen (expCtor (j.cast (congrArg (· + 0) hLen))
      (c.cast (hCtors j.val)))).nf = ((trees.fields (j.cast (congrArg (· + 0) hLen))
        (c.cast (hCtors j.val))).map (OpenBinderT.rename ν)).length
    exact (flatCastCtor_nf (host := host) hLen _).trans (by simpa only [List.length_map] using dimExp _ _)
  have dimPubHost (j : Fin (b.rename ν).types.length) (c : Fin ((b.rename ν).types[j]).ctors.length) :
      (pubHost j c).nf = (synHost.pubFields j c).length := by
    change (flatCastPublicCtor (host := host) hLen (pubCtor (j.cast hLen) (c.cast (hPubCtors j)))).nf =
      ((pub.fields (j.cast hLen) (c.cast (hPubCtors j))).map (OpenBinderT.rename ν)).length
    exact (flatCastPublicCtor_nf (host := host) hLen _).trans (by simpa only [List.length_map] using dimPub _ _)
  have dimsHost (j : Fin (b.rename ν).types.length) :
      ((b.rename ν).types[j]).ctors.length = ctorsOfT synHost.outss j.val :=
    (hPubCtors j).trans ((dims (j.cast hLen)).trans (hCtors j.val).symm)
  have nfHost (j : Fin (b.rename ν).types.length) (c : Fin ((b.rename ν).types[j]).ctors.length) :
      (pubHost j c).nf =
        (expHost (Fin.castAdd synHost.registry.length j) (c.cast (dimsHost j))).nf := by
    change (flatCastPublicCtor (host := host) hLen (pubCtor (j.cast hLen) (c.cast (hPubCtors j)))).nf =
      (flatCastCtor (host := host) hLen (expCtor (Fin.castAdd 0 (j.cast hLen))
        (c.cast (hPubCtors j |>.trans (dims (j.cast hLen)))))).nf
    rw [flatCastCtor_nf (host := host), flatCastPublicCtor_nf (host := host)]
    exact hnfs _ _
  have dimIdxHost (j : Fin (memberCountT (b.rename ν) synHost.registry)) :
      feHost.nidx j = synHost.arity j.val := by
    change (flatCastFormer (host := host) hLen fe).nidx j = roots.arity j.val
    exact hReadFormer.2.1 _
  have hPrivHost (a : Nat) :
      priv a ∉ host.rows.map (·.name) ∧ priv a ∉ blockRowNames (b.rename ν) synHost :=
    ⟨fun h => hPrivFresh a (List.mem_append_left _ h),
      fun h => hPrivFresh a (List.mem_append_right _ h)⟩
  have hNp : feHost.np = (b.rename ν).params := hReadFormer.1
  have hpNames (j : Fin (b.rename ν).types.length) :
      primNamesFn (b.rename ν) j = blockPublicNames b ν (j.cast hLen) := by
    change ((b.types.map (IndDecl.rename ν))[j.val]).sig.name = ν.f (b.types[j.val]).sig.name
    simp [IndDecl.rename, Signature.rename]
  have heNames (j : Fin ((b.rename ν).types.length + synHost.registry.length)) :
      expNamesFn (b.rename ν) synHost priv j =
        blockHostNames b 0 ν priv (j.cast (congrArg (· + 0) hLen)) := by
    cases j using Fin.addCases with
    | left j =>
      change expNamesFn (b.rename ν) synHost priv (Fin.castAdd _ j) =
        blockHostNames b 0 ν priv (Fin.castAdd 0 (j.cast hLen))
      simpa [expNamesFn, blockHostNames, blockPublicNames, Fin.append_left] using hpNames j
    | right a => exact Fin.elim0 a
  have heInj := expNamesFn_inj hPrimNdHost hPrivInj (fun a => (hPrivHost a).2)
  have heFree (i : Fin ((b.rename ν).types.length + synHost.registry.length)) :
      host.ρ.coord (expNamesFn (b.rename ν) synHost priv i) = none := by
    rw [heNames]
    exact hExpFree _
  have hpInj := primNamesFn_inj hPrimNdHost
  have hpFree := fun j => coord_none_of_not_mem_rows host (hHostNames _
    (primNamesFn_mem_blockRowNames (b.rename ν) synHost j))
  classical
  let hostSupport (j : Fin (b.rename ν).types.length) (c : Fin ((b.rename ν).types[j]).ctors.length)
      (hq : Qualifies feHost (fun j => ((b.rename ν).types[j]).ctors.length) j) :
      FlatSupportData host ps hfront.universes
        (expHost (Fin.castAdd 0 j) (c.cast (dimsHost j))) (pubHost j c) (nfHost j c)
        (fun g => supportFinsT (synHost.pubFields j c) g.val) (synHost.P.map Prod.fst)
        (synHost.fields (Fin.castAdd 0 j) (c.cast (dimsHost j))) (synHost.pubFields j c)
        priv (expNamesFn (b.rename ν) synHost priv) (primNamesFn (b.rename ν)) heInj hpInj heFree hpFree := by
    let j₀ := j.cast hLen
    let c₀ : Fin (b.types[j₀]).ctors.length := c.cast (hPubCtors j)
    let e := expCtor (Fin.castAdd 0 j₀) (c₀.cast (dims j₀))
    let pc := pubCtor j₀ c₀
    let oldFields := pub.fields j₀ c₀
    let oldExpanded := trees.fields (Fin.castAdd 0 j₀) (c₀.cast (dims j₀))
    let actP := oldFields.map (OpenBinderT.rename ν)
    let actE := oldExpanded.map (OpenBinderT.rename ν)
    have hq₀ : Qualifies fe (fun j => (b.types[j]).ctors.length) j₀ :=
      ⟨hq.1, (hPubCtors j).symm.trans hq.2.1, hq.2.2⟩
    let supports := hReadSupport j₀ c₀ hq₀
    let ev := Classical.choose supports
    let inc := Classical.choose (Classical.choose_spec supports)
    have hp := Classical.choose_spec (Classical.choose_spec supports)
    have hSource : FlatSupportData host ps hfront.universes e pc (hnfs j₀ c₀)
        (fun g => supportFinsT oldFields g.val) (P.map Prod.fst) actE actP
        priv _ _ hExpInj hPubInj hExpFree hPubFree := by
      refine ⟨ev, inc, hp.1, (fun g => Classical.choice (hp.2.1 g)), fun g => ?_⟩
      obtain ⟨⟨id, dom, hget, hread⟩, ⟨id', dom', hget', hread'⟩⟩ := hp.2.2 g
      have hIds (xs : List OpenBinderT) (n : Nat) :
          ((xs.map (OpenBinderT.rename ν))[n]?).map Prod.fst = (xs[n]?).map Prod.fst := by
        simp [List.getElem?_map, OpenBinderT.rename, Option.map_map, Function.comp_def]
      refine ⟨⟨id, OpenTerm.rename ν dom, ?_, ?_⟩, ⟨id', OpenTerm.rename ν dom', ?_, ?_⟩⟩
      · change (oldExpanded.map (OpenBinderT.rename ν))[g.val]? = _
        rw [List.getElem?_map, (show oldExpanded[g.val]? = some (id, dom) from hget)]
        rfl
      · simpa only [actE, hIds, oldExpanded, oldFields, List.length_nil, Nat.add_zero, ev, inc] using hread
      · simp only [actP, oldFields, List.getElem?_map, hget', Option.map_some, OpenBinderT.rename]
      · simpa only [actP, hIds, oldFields, List.length_nil, Nat.add_zero, ev, inc] using hread'
    have hL : (fun g : Fin (expHost (Fin.castAdd 0 j) (c.cast (dimsHost j))).nf =>
        supportFinsT (synHost.pubFields j c) g.val) =
        (fun g : Fin (expHost (Fin.castAdd 0 j) (c.cast (dimsHost j))).nf =>
          supportFinsT oldFields g.val) := by
      funext g
      change supportFinsT actP g.val = supportFinsT oldFields g.val
      exact block_flat_support_rename ν oldFields g.val
    rw [hL]
    change FlatSupportData host ps hfront.universes
      (flatCastCtor (host := host) hLen (j := Fin.castAdd 0 j) e) (flatCastPublicCtor (host := host) hLen pc)
      (nfHost j c) (fun g => supportFinsT oldFields g.val) ((P.map (OpenBinderT.rename ν)).map Prod.fst)
      actE actP priv (expNamesFn (b.rename ν) synHost priv) (primNamesFn (b.rename ν))
      heInj hpInj heFree hpFree
    simpa only [List.map_map, OpenBinderT.rename, Function.comp_def] using
      flatCastSupportData (j := j) (ec := e) (pc := pc) (nf' := nfHost j c) hLen heNames hpNames hSource
  refine ⟨{ universes_nodup := hfront.universes
            primNames_nodup := hPrimNdHost
            priv := priv
            priv_inj := hPrivInj
            priv_fresh := hPrivHost
            names_fresh := hHostNames
            fe := feHost
            np_eq := hNp
            entry := fun a => Fin.elim0 a
            entryDecor := fun a => Fin.elim0 a
            entryDecor_eq := fun a => Fin.elim0 a
            ctor := expHost
            pubCtor := pubHost
            dims_idx := dimIdxHost
            dims_ctor := dimExpHost
            dims_pub := dimPubHost
            dims_prim_ctors := dimsHost
            dims_aux_ctors := fun a => Fin.elim0 a
            dims_aux_nf := fun a => Fin.elim0 a
            nf_eq := nfHost
            support := fun j c hq => (hostSupport j c hq).support
            inc := fun j c hq => (hostSupport j c hq).inc
            inc_eq := fun j c hq => (hostSupport j c hq).inc_eq
            supported := fun j c hq => (hostSupport j c hq).typed
            reads := ?_
            restrictedReads := fun j c hq => (hostSupport j c hq).read
            elimination := ?_ }⟩
  case refine_1 =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun j => ?_, hReadFormer.2.2.2, ?_, ?_⟩
      · exact hReadFormer.2.2.1 (j.cast (congrArg (· + 0) hLen))
      · intro j c
        have hfree := fun j => coord_none_of_not_mem_rows host (hHostNames _
          (primNamesFn_mem_blockRowNames (b.rename ν) synHost j))
        exact block_flat_cast_pub_root (host := host) hLen _ _ hpNames hPubInj hPubFree
          (primNamesFn_inj hPrimNdHost) hfree _ (hReadPublic.1 (j.cast hLen) (c.cast (hPubCtors j)))
      · intro j c
        have hefree (i : Fin ((b.rename ν).types.length + synHost.registry.length)) :
            host.ρ.coord (expNamesFn (b.rename ν) synHost priv i) = none := by
          rw [heNames]
          exact hExpFree _
        exact block_flat_cast_ctor_root (host := host) hLen _ _ heNames hExpInj hExpFree
          (expNamesFn_inj hPrimNdHost hPrivInj (fun a => (hPrivHost a).2)) hefree _
            (hReadExpanded.1 (j.cast (congrArg (· + 0) hLen)) (c.cast (hCtors j.val)))
    · intro j c
      let j₀ := j.cast (congrArg (· + 0) hLen)
      let c₀ : Fin (ctorsOfT roots.outss j₀.val) := c.cast (hCtors j.val)
      let fs := (trees.fields j₀ c₀).map (OpenBinderT.rename ν)
      let us := (trees.unannotated j₀ c₀).map (OpenTerm.rename ν)
      let xs (g : Nat) := P.map Prod.fst ++ ((trees.fields j₀ c₀).take g).map Prod.fst
      let claim (n : Nat) (f : FormerEv host.E ps.length (n + 0)) (i : Fin (n + 0))
          (ev : CtorEv (p := n) (r := 0) f i) (names : Fin (n + 0) → Model.Name)
          (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none) :=
        let ρ := axRoles host.ρ f.A names hi hf (n + 0) (Nat.le_refl _)
        ∀ (g : Fin fs.length) (hDim : ev.nf = fs.length),
          let gc : Fin ev.nf := ⟨g.val, by rw [hDim]; exact g.isLt⟩
          let Γ := f.paramsUp (n + 0) ++ teleTake ev.Φ gc gc.isLt.le
          CertReads f.expEnv ρ ps hfront.universes (LocalTele.ofCtx Γ) (localMapT (xs g.val) (f.np + g.val))
            (OpenTerm.close priv (fs[g]).2) (ev.Φw gc) ∧
          ∃ hu : g.val < us.length,
            CertReads f.expEnv ρ ps hfront.universes (LocalTele.ofCtx Γ) (localMapT (xs g.val) (f.np + g.val))
              (OpenTerm.close priv us[g.val]) (teleAt ev.Φ gc)
      have hSrc : claim b.types.length fe j₀ (expCtor j₀ c₀) _ hExpInj hExpFree := by
        intro g hDim
        let g₀ : Fin (trees.fields j₀ c₀).length := g.cast (List.length_map _)
        obtain ⟨hf, hu, htu⟩ := hReadExpanded.2.1 j₀ c₀ g₀
        refine ⟨?_, by simpa [us, g₀] using hu, ?_⟩
        · simpa only [fs, Fin.getElem_fin, List.getElem_map, OpenBinderT.rename, g₀, Fin.val_cast,
            xs, List.length_nil, Nat.add_zero] using hf
        · simpa only [us, List.getElem_map, g₀, Fin.val_cast, xs, List.length_nil, Nat.add_zero] using htu
      intro g
      have hh := block_flat_cast_ctor_fact (host := host) hLen _ _ heNames hExpInj hExpFree heInj heFree
        (expCtor j₀ c₀) claim hSrc g (dimExpHost j c)
      have hIds : synHost.P.map Prod.fst ++ ((synHost.fields j c).take g.val).map Prod.fst = xs g.val := by
        change ((P.map (OpenBinderT.rename ν)).map Prod.fst) ++ (((trees.fields j₀ c₀).map
          (OpenBinderT.rename ν)).take g.val).map Prod.fst = _
        simp [xs, ← List.map_take, List.map_map, Function.comp_def, OpenBinderT.rename]
      let ρ := axRoles host.ρ feHost.A (expNamesFn (b.rename ν) synHost priv) heInj heFree
        ((b.rename ν).types.length + 0) (Nat.le_refl _)
      let gc : Fin (expHost j c).nf := ⟨g.val, by rw [dimExpHost]; exact g.isLt⟩
      let Γ := feHost.paramsUp ((b.rename ν).types.length + synHost.registry.length) ++ teleTake (expHost j c).Φ gc gc.isLt.le
      change CertReads feHost.expEnv ρ ps hfront.universes (LocalTele.ofCtx Γ)
          (localMapT (synHost.P.map Prod.fst ++ ((synHost.fields j c).take g.val).map Prod.fst)
            (feHost.np + g.val))
          (OpenTerm.close priv (fs[g]).2) ((expHost j c).Φw gc) ∧
        ∃ hu : g.val < us.length,
          CertReads feHost.expEnv ρ ps hfront.universes (LocalTele.ofCtx Γ)
            (localMapT (synHost.P.map Prod.fst ++ ((synHost.fields j c).take g.val).map Prod.fst)
              (feHost.np + g.val))
            (OpenTerm.close priv us[g.val]) (teleAt (expHost j c).Φ gc)
      rw [hIds]
      exact hh
    · intro j c g
      let j₀ := j.cast (congrArg (· + 0) hLen)
      let c₀ : Fin (ctorsOfT roots.outss j₀.val) := c.cast (hCtors j.val)
      let g₀ : Fin (trees.fields j₀ c₀).length := g.cast (by
        change ((trees.fields j₀ c₀).map (OpenBinderT.rename ν)).length = _
        rw [List.length_map])
      let shape : Option (Nat × List OpenTerm) := match trees.exits j₀ c₀ g₀ with
        | .ordinary => none
        | .recursive (.inl t) idx => some (t.val, idx.map (OpenTerm.rename ν))
        | .recursive (.inr a) _ => Fin.elim0 a
      let args := (trees.args j₀ c₀ g₀).map (OpenBinderT.rename ν)
      let tail := OpenTerm.rename ν (trees.tails j₀ c₀ g₀)
      let xs := P.map Prod.fst ++ ((trees.fields j₀ c₀).take g.val).map Prod.fst
      let claim (n : Nat) (f : FormerEv host.E ps.length (n + 0)) (i : Fin (n + 0))
          (ev : CtorEv (p := n) (r := 0) f i) (names : Fin (n + 0) → Model.Name)
          (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none) :=
        let ρ := axRoles host.ρ f.A names hi hf (n + 0) (Nat.le_refl _)
        ∀ hs : g.val < ev.nf,
          let gc : Fin ev.nf := ⟨g.val, hs⟩
          let Γ := f.paramsUp (n + 0) ++ teleTake ev.Φ gc gc.isLt.le
          match shape, ev.exit gc with
          | none, .ordinary O _ => CertReads f.expEnv ρ ps hfront.universes
              (LocalTele.ofCtx Γ) (localMapT xs (f.np + g.val))
              (OpenTerm.close priv (OpenTermH.bindRaw false args tail)) O
          | some (t, idx), .recursive arity Δ t' κ _ _ =>
            args.length = arity ∧ t = t'.val ∧
            (∀ (i : Fin arity) (hi : i.val < args.length),
              let Γi := Γ ++ teleTake Δ i.val i.isLt.le
              CertReads f.expEnv ρ ps hfront.universes
                (LocalTele.ofCtx Γi) (localMapT (xs ++ (args.take i.val).map Prod.fst) (f.np + g.val + i.val))
                (OpenTerm.close priv (args[i.val]'hi).2) (teleAt Δ i)) ∧
            (∀ (i : Fin (f.nidx t')) (hi : i.val < idx.length),
              CertReads f.expEnv ρ ps hfront.universes
                (LocalTele.ofCtx (Γ ++ Δ)) (localMapT (xs ++ args.map Prod.fst) (f.np + g.val + arity))
                (OpenTerm.close priv idx[i.val]) (κ i))
          | _, _ => False
      have hSrc : claim b.types.length fe j₀ (expCtor j₀ c₀) _ hExpInj hExpFree := by
        intro hs
        have hOld := hReadExpanded.2.2.1 j₀ c₀ g₀
        have hg : (⟨g.val, hs⟩ : Fin (expCtor j₀ c₀).nf) =
            ⟨g₀.val, by rw [dimExp]; exact g₀.isLt⟩ := rfl
        dsimp only [claim]
        cases he : trees.exits j₀ c₀ g₀ with
        | ordinary =>
          have hBind : OpenTerm.rename ν (OpenTermH.bindRaw false (trees.args j₀ c₀ g₀)
              (trees.tails j₀ c₀ g₀)) = OpenTermH.bindRaw false args tail := by
            simp only [OpenTerm.rename, openTermH_mapHead_bindRaw, args, tail, OpenBinderT.rename]
            rfl
          cases hf : (expCtor j₀ c₀).exit ⟨g.val, hs⟩ <;>
            simpa only [shape, he, hf, ← hg, hBind, g₀, xs, Fin.val_cast, List.length_nil, Nat.add_zero] using hOld
        | recursive t idx =>
          rcases t with t | a
          · cases hf : (expCtor j₀ c₀).exit ⟨g.val, hs⟩ <;>
              simpa [shape, he, hf, ← hg, args, tail, OpenBinderT.rename, ← List.map_take, List.map_map,
                Function.comp_def, xs, g₀] using hOld
          · exact Fin.elim0 a
      have hNew0 : claim (b.rename ν).types.length feHost j (expHost j c)
          (expNamesFn (b.rename ν) synHost priv) heInj heFree :=
        block_flat_cast_ctor_fact (host := host) hLen _ _ heNames hExpInj hExpFree heInj heFree
          (expCtor j₀ c₀) claim hSrc
      have hNew := hNew0 (by rw [dimExpHost]; exact g.isLt)
      have hIds : synHost.P.map Prod.fst ++ ((synHost.fields j c).take g.val).map Prod.fst = xs := by
        change ((P.map (OpenBinderT.rename ν)).map Prod.fst) ++
          (((trees.fields j₀ c₀).map (OpenBinderT.rename ν)).take g.val).map Prod.fst = _
        simp [xs, ← List.map_take, List.map_map, Function.comp_def, OpenBinderT.rename]
      have hExit : synHost.exits j c g = (match (trees.exits j₀ c₀ g₀).rename ν with
        | .ordinary => .ordinary
        | .recursive (.inl t) idx => .recursive (.inl (t.cast hLen.symm)) idx
        | .recursive (.inr a) idx => .recursive (.inr a) idx) := by
        dsimp only [synHost, syn, blockFlatSyn, BlockSyn.rename, BlockSyn.keep]
        cases he : (trees.exits j₀ c₀ g₀).rename ν with
        | ordinary => simp only [he]
        | recursive t idx =>
          rcases t with t | a
          · simp only [he]
          · exact Fin.elim0 a
      let F : FormerEv host.E ps.length ((b.rename ν).types.length + 0) := feHost
      let ev : CtorEv (p := (b.rename ν).types.length) (r := 0) F j := expHost j c
      let gc : Fin ev.nf := ⟨g.val, by exact (dimExpHost j c).symm ▸ g.isLt⟩
      let ρ := axRoles host.ρ F.A (expNamesFn (b.rename ν) synHost priv) heInj heFree
        ((b.rename ν).types.length + 0) (Nat.le_refl _)
      let Γ := F.paramsUp ((b.rename ν).types.length + 0) ++ teleTake ev.Φ gc gc.isLt.le
      have hArgs : synHost.args j c g = args := rfl
      have hTail : synHost.tails j c g = tail := rfl
      simp only [synHost] at hExit hIds hArgs hTail
      dsimp only [claim] at hNew
      cases he : trees.exits j₀ c₀ g₀ with
      | ordinary =>
        cases hf : (expHost j c).exit ⟨g.val, by rw [dimExpHost]; exact g.isLt⟩ with
        | ordinary O _ =>
          simp only [hExit, he, FieldExitT.rename, hIds, hArgs, hTail, expAxRoles, hf, shape] at hNew ⊢
          change CertReads F.expEnv ρ ps hfront.universes
            (LocalTele.ofCtx Γ) (localMapT xs (F.np + g.val))
            (OpenTerm.close priv (OpenTermH.bindRaw false args tail)) O
          exact hNew
        | recursive =>
          simpa only [hExit, he, FieldExitT.rename, hIds, hArgs, hTail, expAxRoles, hf, shape] using hNew
      | recursive t idx =>
        rcases t with t | a
        · cases hf : (expHost j c).exit ⟨g.val, by rw [dimExpHost]; exact g.isLt⟩ with
          | ordinary =>
            simpa only [hExit, he, FieldExitT.rename, hIds, hArgs, hTail, expAxRoles, hf, shape, Fin.val_cast]
              using hNew
          | recursive arity Δ t' κ _ _ =>
            simp only [hExit, he, FieldExitT.rename, hIds, hArgs, hTail, expAxRoles, hf, shape, Fin.val_cast]
              at hNew ⊢
            let Δ₀ : Metalean.Ctx
                (Leap.SessionTheory.famAxSigs host.ζ ps.length ((b.rename ν).types.length + 0))
                ps.length (F.np + g.val) (F.np + g.val + arity) := Δ
            refine ⟨hNew.1, hNew.2.1, ?_, ?_⟩
            · intro i hi
              change CertReads F.expEnv ρ ps hfront.universes
                (LocalTele.ofCtx (Γ ++ teleTake Δ₀ i.val i.isLt.le))
                (localMapT (xs ++ (args.take i.val).map Prod.fst) (F.np + g.val + i.val))
                (OpenTerm.close priv (args[i.val]'hi).2) (teleAt Δ₀ i)
              exact hNew.2.2.1 i hi
            · intro i hi
              change CertReads F.expEnv ρ ps hfront.universes
                (LocalTele.ofCtx (Γ ++ Δ₀)) (localMapT (xs ++ args.map Prod.fst) (F.np + g.val + arity))
                (OpenTerm.close priv (idx.map (OpenTerm.rename ν))[i.val]) (κ i)
              exact hNew.2.2.2 i hi
        · exact Fin.elim0 a
    · intro j c
      let j₀ := j.cast (congrArg (· + 0) hLen)
      let c₀ : Fin (ctorsOfT roots.outss j₀.val) := c.cast (hCtors j.val)
      let oldArgs := (trees.ret j₀ c₀).spine.2.drop b.params
      let args := oldArgs.map (OpenTerm.rename ν)
      let xs := P.map Prod.fst ++ (trees.fields j₀ c₀).map Prod.fst
      let claim (n : Nat) (f : FormerEv host.E ps.length (n + 0)) (j : Fin (n + 0))
          (ec : CtorEv (p := n) (r := 0) f j) (names : Fin (n + 0) → Model.Name)
          (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none) :=
        let ρ := axRoles host.ρ f.A names hi hf (n + 0) (Nat.le_refl _)
        ∀ i : Fin (f.nidx j), ∃ hi : i.val < args.length,
          CertReads f.expEnv ρ ps hfront.universes
            (LocalTele.ofCtx (f.paramsUp (n + 0) ++ ec.Φ))
            (localMapT xs (f.np + ec.nf)) (OpenTerm.close priv args[i.val]) (ec.is i)
      have hSrc : claim b.types.length fe j₀ (expCtor j₀ c₀) _ hExpInj hExpFree := by
        intro i
        obtain ⟨hi, hRead⟩ := hReadExpanded.2.2.2 j₀ c₀ i
        exact ⟨by simpa only [args, List.length_map] using hi,
          by simpa only [args, oldArgs, List.getElem_map, xs, List.length_nil, Nat.add_zero] using hRead⟩
      have hNew := block_flat_cast_ctor_fact (host := host) hLen _ _ heNames hExpInj hExpFree heInj heFree
        (expCtor j₀ c₀) claim hSrc
      have hRet : (synHost.ret j c).spine.2.drop (b.rename ν).params = args := by
        change (OpenTerm.rename ν (trees.ret j₀ c₀)).spine.2.drop b.params = args
        simp only [args, oldArgs, OpenTerm.rename, openTermH_mapHead_spine, List.map_drop]
      have hIds : synHost.P.map Prod.fst ++ (synHost.fields j c).map Prod.fst = xs := by
        change ((P.map (OpenBinderT.rename ν)).map Prod.fst) ++
          ((trees.fields j₀ c₀).map (OpenBinderT.rename ν)).map Prod.fst = _
        simp [xs, List.map_map, Function.comp_def, OpenBinderT.rename]
      let ρ := axRoles host.ρ feHost.A (expNamesFn (b.rename ν) synHost priv) heInj heFree
        ((b.rename ν).types.length + 0) (Nat.le_refl _)
      change ∀ i : Fin (feHost.nidx j),
        ∃ hi : i.val < ((synHost.ret j c).spine.2.drop (b.rename ν).params).length,
          CertReads feHost.expEnv ρ ps hfront.universes
            (LocalTele.ofCtx (feHost.paramsUp ((b.rename ν).types.length + synHost.registry.length) ++ (expHost j c).Φ))
            (localMapT (synHost.P.map Prod.fst ++ (synHost.fields j c).map Prod.fst) (feHost.np + (expHost j c).nf))
            (OpenTerm.close priv ((synHost.ret j c).spine.2.drop (b.rename ν).params)[i.val]) ((expHost j c).is i)
      rw [hRet, hIds]
      exact hNew
    · intro j c
      let j₀ := j.cast hLen
      let c₀ : Fin (b.types[j₀]).ctors.length := c.cast (hPubCtors j)
      let claim (n : Nat) (f : FormerEv host.E ps.length (n + 0)) (i : Fin n)
          (pc : PubCtorEv (p := n) (r := 0) f i) (names : Fin n → Model.Name)
          (hi : Function.Injective names) (hf : ∀ j, host.ρ.coord (names j) = none) :=
        let ρ := axRoles host.ρ (fun i => f.A (Fin.castAdd 0 i)) names hi hf n (Nat.le_refl _)
        ∃ ds, openPiDoms (b.params + pc.nf) (synHost.pubRoot j c).toOpen = some ds ∧
          ∀ x : Fin pc.nf, ∃ (hx : b.params + x.val < ds.length) (u : OpenTerm),
            UnannotatesT synHost.unaryGadgets synHost.binaryGadgets ds[b.params + x.val] u ∧
            CertReads f.pubEnv ρ ps hfront.universes
              (LocalTele.ofCtx (f.paramsUp n ++ teleTake pc.Wu x x.isLt.le)) (fun _ => none)
              (OpenTerm.close priv u) (teleAt pc.Wu x)
      have hSrc : claim b.types.length fe j₀ (pubCtor j₀ c₀) _ hPubInj hPubFree :=
        hReadPublicPruned j₀ c₀
      have hfree := fun j => coord_none_of_not_mem_rows host (hHostNames _
        (primNamesFn_mem_blockRowNames (b.rename ν) synHost j))
      exact block_flat_cast_pub_fact (host := host) hLen _ _ hpNames hPubInj hPubFree
        (primNamesFn_inj hPrimNdHost) hfree (pubCtor j₀ c₀) claim hSrc
    · exact fun a => Fin.elim0 a
    · obtain ⟨⟨hp, hParams⟩, hIndex⟩ := hReadBinders
      refine ⟨⟨by simpa [synHost, syn, BlockSyn.rename, BlockSyn.keep, blockFlatSyn, feHost, flatCastFormer] using hp,
        fun i => ?_⟩, fun j => ?_⟩
      · obtain ⟨D, u, hD, hEq⟩ := hParams i
        refine ⟨D, u, ?_, hEq⟩
        simpa [synHost, syn, BlockSyn.rename, BlockSyn.keep, blockFlatSyn, feHost, flatCastFormer,
          ← List.map_take, List.map_map, List.getElem_map, OpenBinderG.rename, Function.comp_def] using hD
      · let j₀ := j.cast (congrArg (· + 0) hLen)
        obtain ⟨hj, hBind⟩ := hIndex j₀
        have hji : (synHost.genSorts j).indices.length = feHost.nidx j := by
          change (((sorts j₀).indices).map (OpenBinderG.rename ν)).length = fe.nidx j₀
          rw [List.length_map]
          exact hj
        refine ⟨hji, fun i => ?_⟩
        obtain ⟨D, u, hD, hEq⟩ := hBind i
        refine ⟨D, u, ?_, hEq⟩
        simpa [synHost, syn, BlockSyn.rename, BlockSyn.keep, blockFlatSyn, feHost, flatCastFormer,
          GenSortT.rename, j₀, ← List.map_take, List.map_map, List.getElem_map, OpenBinderG.rename, Function.comp_def] using hD
  case refine_2 =>
    intro hProp
    obtain ⟨hLarge, hSingle⟩ := hElimination hProp
    have hm : memberCountT (b.rename ν) synHost.registry = memberCountT b List.nil := hLen
    refine ⟨fun h => hLarge (hm ▸ h), fun h => ?_⟩
    rcases hSingle (hm ▸ h) with hLevel | hEmpty | ⟨j, c, hCounts, hFields⟩
    · exact Or.inl hLevel
    · refine Or.inr (Or.inl (fun j => ?_))
      exact (hCtors j.val).trans (hEmpty (j.cast (congrArg (· + 0) hLen)))
    · let j' := j.cast (congrArg (· + 0) hLen.symm)
      let c' : Fin (ctorsOfT synHost.outss j'.val) := c.cast (hCtors j'.val).symm
      refine Or.inr (Or.inr ⟨j', c', (hCtors j'.val).trans hCounts, fun x => ?_⟩)
      have hFieldMap : synHost.fields j' c' = (trees.fields j c).map (OpenBinderT.rename ν) := by
        change (trees.fields _ _).map (OpenBinderT.rename ν) = _
        congr 2
      let x₀ : Fin (trees.fields j c).length := x.cast (by rw [hFieldMap, List.length_map])
      rcases hFields x₀ with hFixed | hSort
      · apply Or.inl
        have hRet : synHost.ret j' c' = OpenTerm.rename ν (trees.ret j c) := by
          change OpenTerm.rename ν (trees.ret _ _) = _
          congr 2
        unfold BlockSyn.Fixed
        rw [hRet]
        have hId : ((synHost.fields j' c')[x]).1 = ((trees.fields j c)[x₀]).1 := by
          simp only [Fin.getElem_fin, hFieldMap, List.getElem_map, x₀, Fin.val_cast, OpenBinderT.rename]
        rw [hId]
        simp only [OpenTerm.rename, openTermH_mapHead_spine, BlockDecl.rename, ← List.map_drop]
        exact List.mem_map.mpr ⟨_, hFixed, rfl⟩
      · apply Or.inr
        change (flatCastCtor (host := host) hLen _).u _ = _
        exact (flatCastCtor_u (host := host) hLen _ _).trans hSort

section NestedPublicRoute

open Leap.Refinement.Fixpoint Leap.Refinement.Models

private theorem arena_try_get_past {α : Type} [ArenaRecord α]
    {a : verified_arena.Arena α} {i : Usize} (hb : FlatBaseOK ArenaRecord.record a.base)
    (hi : arenaLen a ≤ i.val) :
    verified_arena.Arena.try_get ArenaRecord.record a i = .ok none := by
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hvl := hb.valuesLe
  have him : i.val ≤ Usize.max := by scalar_tac
  have hsub : ∀ n : Usize, n.val ≤ i.val →
      (core.num.Usize.wrapping_sub i n).val = i.val - n.val := by
    intro n hn
    have hn' : n.val ≤ Usize.max := by scalar_tac
    rw [core.num.Usize.wrapping_sub_val_eq, show i.val + (UScalar.size .Usize - n.val) =
      (i.val - n.val) + UScalar.size .Usize by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
    Slice.from_val, List.getElem?_eq_none (show a.base.values.val.length ≤ i.val by omega),
    hsub a.base.len (by omega), List.getElem?_eq_none (show a.tail.val.length ≤ i.val - a.base.len.val by omega)]
  unfold storage.Base.get_packed
  cases hf : a.base.flat with
  | none => simp [core.option.Option.as_ref]
  | some fl =>
    obtain ⟨-, hsl, htl, -⟩ := hb.flatOK fl hf
    have hge : fl.sealed_len ≤ i := by
      rw [UScalar.le_equiv]; omega
    simp only [core.option.Option.as_ref, bind_ok, ge_iff_le, hge, ↓reduceIte, lift,
      alloc.vec.Vec.deref, Slice.from_val, slice_get_usize_spec]
    have bound : fl.tail.val.length ≤ (Usize.wrapping_sub i fl.sealed_len).val := by
      change fl.tail.val.length ≤ (core.num.Usize.wrapping_sub i fl.sealed_len).val
      rw [hsub fl.sealed_len (by omega)]
      omega
    rw [List.getElem?_eq_none bound]

private theorem arena_index_same {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (h : ArenaExtends a b) (back : ArenaExtends b a)
    (i : Usize) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record a i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record b i := by
  by_cases hi : i.val < arenaLen a
  · obtain ⟨x, hx⟩ := ha.cells _ hi
    rw [arena_index_of_cell ha hx, arena_index_of_cell hb (h _ _ hx)]
  · have hl := arenaLen_le_of_extends hb ha back
    have atA := arena_try_get_past ha.base (Nat.le_of_not_gt hi)
    have atB := arena_try_get_past hb.base (hl.trans (Nat.le_of_not_gt hi))
    unfold verified_arena.Arena.try_get at atA atB
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
    simp only [lift, bind_ok, alloc.sync.Arc.deref] at atA atB ⊢
    rw [atA, atB]

private theorem view_node_same {a b : scope_backend.Storage}
    (ha : TermStoreWF a) (hb : TermStoreWF b) (h : TermArenasExtend a b) (back : TermArenasExtend b a)
    (e : U32) : scope_backend.Storage.view_node a e = scope_backend.Storage.view_node b e := by
  have packed (i : Usize) :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord a.packed i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord b.packed i :=
    arena_index_same ha.packed hb.packed h.packed back.packed i
  have extra (i : Usize) :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArrayU322.Insts.Leap_kernelStoragePageRecord a.extra i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArrayU322.Insts.Leap_kernelStoragePageRecord b.extra i :=
    arena_index_same ha.extra hb.extra h.extra back.extra i
  have viewPacked (p : scope_backend.PackedNode) :
      scope_backend.Storage.view_packed a p = scope_backend.Storage.view_packed b p := by
    simp only [scope_backend.Storage.view_packed.eq_def, scope_backend.PackedNode.decode_view.eq_def]
    cases p.kind <;> try rfl
    all_goals
      change (do
        let ar ← scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once a p.b
        _) = _
      simp only [scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once,
        extra]
      rfl
  simp only [scope_backend.Storage.view_node.eq_def, packed, viewPacked]

/-- A rewind to the same term and level cells preserves gadget lookup. -/
private theorem gadgets_find_same {a b : parse.Input}
    (ha : TermStoreWF a.t.scope) (hb : TermStoreWF b.t.scope)
    (hla : ArenaWF a.t.u.levels) (hlb : ArenaWF b.t.u.levels)
    (h : ArenasExtend a b) (back : ArenasExtend b a) (he : b.env = a.env) (hc : b.context = a.context) :
    inductive.Gadgets.find a.t a.env a.context = inductive.Gadgets.find b.t b.env b.context := by
  have hn := view_node_same ha hb h.2.2.1 back.2.2.1
  have hl (i : Usize) :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index level_ast.Univ.Insts.Leap_kernelStoragePageRecord
        a.t.u.levels i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index level_ast.Univ.Insts.Leap_kernelStoragePageRecord
        b.t.u.levels i :=
    arena_index_same hla hlb h.2.2.2.1 back.2.2.2.1 i
  have same (nm : Str) (binary : Bool) :
      inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
        (a.env, a.context, a.t) (nm, binary) =
      inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
        (a.env, a.context, b.t) (nm, binary) := by
    erw [inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call.eq_def,
      inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call.eq_def]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref.eq_def, bind_ok, hn, hl]
  simp only [he, hc, inductive.Gadgets.find.eq_def, same]


private theorem block_nested_denotes_mono {a z : parse.Input}
    {inds : List inductive.Ind} {ctors : List inductive.Ctor} {header : inductive.BlockHeader}
    {b : BlockDecl} (hx : ArenasExtend a z)
    (h : DenotesBlockInputs a inds ctors header b) : DenotesBlockInputs z inds ctors header b := by
  obtain ⟨hne, hnp, hnames, hnd, hps, hl, hctors, hlen, hsig⟩ := h
  exact ⟨hne, hnp, hnames, hnd, hps, hl.imp (fun _ _ hp => hx.2.2.2.1 _ _ hp),
    hctors, hlen, hsig.imp (fun _ _ hi =>
      ⟨hi.1.mono hx, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
        hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
        hi.2.2.2.2.2.2.2.2.imp (fun _ _ hc => ⟨hc.1.mono hx, hc.2⟩)⟩)⟩

private theorem block_nested_root_denotes_mono {a z : parse.Input} {b : BlockDecl} {reg : Registry}
    {roots : BlockExpandedRoots b reg} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {priv : Nat → Model.Name} (hx : ArenasExtend a z)
    (h : BlockStageRootsDenote roots a inds ctors priv) : BlockStageRootsDenote roots z inds ctors priv := by
  refine ⟨h.1, ?_, h.2.2.1, ?_⟩
  · intro j
    obtain ⟨i, hi, ha, ht, head, hh, hn⟩ := h.2.1 j
    exact ⟨i, hi, ha, ht.mono hx, head, hh, hn.mono hx⟩
  · intro j c
    obtain ⟨i, d, hi, hd, ht⟩ := h.2.2.2 j c
    exact ⟨i, d, hi, hd, ht.mono hx⟩

private theorem block_nested_registry_mono {a z : parse.Input} {b : BlockDecl} {reg : Registry}
    {roots : BlockExpandedRoots b reg} {nst : inductive.Nested} {priv : Nat → Model.Name}
    {P : List OpenBinderT} (hx : ArenasExtend a z) (h : BlockRegistryDenotes roots a nst priv)
    (hp : BlockStageParams a priv nst.params nst.locals P) :
    BlockRegistryDenotes roots z nst priv := by
  refine ⟨h.1, ?_, block_nested_root_denotes_mono hx h.2.2⟩
  intro i
  obtain ⟨n, occ, hocc, hname, d, hd, hdName, hterm⟩ := h.2.1 i
  have cellEq : ∀ p ∈ nst.params.val, termCell a.t.scope p.val = termCell z.t.scope p.val := by
    intro p hm
    obtain ⟨_, den, _⟩ := Layered.Check.forall₂_mem_left hp hm
    obtain ⟨_, hr⟩ := DenotesTerm.exists_raw den
    obtain ⟨_, hcell⟩ := rawDenotesCell hr
    exact hcell.trans (hx.2.2.1.node hcell).symm
  refine ⟨n, occ, hocc, hname.mono hx, d, hd, hdName, ?_⟩
  have agree : (nst.params.val.filterMap fun v =>
      match termCell a.t.scope v.val with | some (.Free x) => some x.val | _ => none) =
      (nst.params.val.filterMap fun v =>
      match termCell z.t.scope v.val with | some (.Free x) => some x.val | _ => none) := by
    apply List.filterMap_congr
    intro p hm
    rw [cellEq p hm]
  erw [← agree]
  exact hterm.mono hx

private theorem block_nested_scope_mono {a z : parse.Input} {b : BlockDecl} {reg : Registry}
    {roots : BlockExpandedRoots b reg} {inds : Slice inductive.Ind} {priv : Nat → Model.Name}
    (hx : ArenasExtend a z) (h : BlockExpandedRootScope roots a inds priv) :
    BlockExpandedRootScope roots z inds priv := by
  refine ⟨?_, h.2⟩
  intro j
  obtain ⟨i, hi, hn, hf⟩ := h.1 j
  exact ⟨i, hi, hn.mono hx, hf⟩

private theorem block_nested_dims_mono {b : BlockDecl} {reg : Registry}
    {roots : BlockExpandedRoots b reg} {a z : parse.Input} {before after : inductive.Nested}
    {host : Pred} {ν : Renaming} {n : Usize}
    (hcount : inductive.Nested.set_nested_count before n = .ok after)
    (ht : termLen a.t.scope ≤ termLen z.t.scope) (hl : arenaLen a.t.u.levels ≤ arenaLen z.t.u.levels)
    (hdims : BlockContainerDimensions host ν roots a before) :
    BlockContainerDimensions host ν roots z after := by
  obtain ⟨shape, values⟩ := setNestedCount hcount
  refine ⟨hdims.1, fun j => ?_⟩
  obtain ⟨J, η, sort, coord, arity, hctors⟩ := hdims.2 j
  refine ⟨J, η, sort, coord, arity, fun c => ?_⟩
  obtain ⟨i, ctor, hi, hc, hfields, hh⟩ := hctors c
  refine ⟨{ i with nested := n }, ctor, ?_, ?_, hfields, DeclHandlesIn.grow_bounds ht hl hh⟩
  · rw [values, List.getElem?_map, hi]
    rfl
  · rw [show after.ctors = before.ctors by rw [shape]]
    exact hc

/-- The successful nested source calls through installation of the public constructor rows. -/
private structure NestedPublicCalls (reply : env.Environment → DeclMapReply) (cur : parse.Input)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (recnames : Slice U32)
    (first : inductive.Ind) where
  input1 : parse.Input
  input2 : parse.Input
  input3 : parse.Input
  input4 : parse.Input
  input5 : parse.Input
  input6 : parse.Input
  input7 : parse.Input
  input8 : parse.Input
  input9 : parse.Input
  checks1 : nbe.Store
  checks4 : nbe.Store
  freshChecks : nbe.Store
  store7 : nbe.Store
  store8 : nbe.Store
  start : inductive.Nested
  nst : inductive.Nested
  nst' : inductive.Nested
  order : alloc.vec.Vec Usize
  aux : alloc.vec.Vec U32
  recmap : alloc.vec.Vec (U32 × U32)
  recursive : Bool
  refl : Bool
  res : U32
  indexes : alloc.vec.Vec U32
  restored : alloc.vec.Vec env.Decl
  opening : inductive.Nested.new cur checks inds ctors = .ok (.Ok start, input1, checks1)
  replaced : inductive.Nested.replace_ctors start input1 = .ok (.Ok (), nst, input2)
  orderEq : inductive.Nested.group_order nst input2 = .ok (.Ok order)
  hNonzero : alloc.vec.Vec.len nst.mapping ≠ 0#usize
  counted : inductive.Nested.set_nested_count nst (alloc.vec.Vec.len nst.mapping) = .ok nst'
  allocation : inductive.Nested.recursor_names nst' input2 inds recnames = .ok (.Ok (aux, recmap), input3)
  savedEq : withSavedDeclsGenAuxReply (reply input3.env) input3 (checks1, nst', inds, ctors, aux, recmap) =
      .ok (.Ok (recursive, refl, res, indexes, restored), input4, (checks4, nst', inds, ctors, aux, recmap))
  zero : inductive.Nested.check_zero_rank nst' input4 res = .ok (.Ok (), input5)
  reset : nbe.Store.reset_keeping_verdicts checks4 = .ok freshChecks
  declareFormers : inductive.declare_inductives input5 inds recursive res (alloc.vec.Vec.deref indexes) =
    .ok (.Ok (), input6)
  originalCtors : inductive.Nested.check_original_ctors nst' input6 freshChecks inds ctors res =
    .ok (.Ok (), input7, store7)
  occurrences : inductive.Nested.check_occurrences nst' input7 store7 = .ok (.Ok (), input8, store8)
  declareCtors : inductive.declare_constructors input8 ctors first.params = .ok (.Ok (), input9)

set_option maxHeartbeats 1500000 in
private theorem nested_public_calls {reply : env.Environment → DeclMapReply} {cur out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {first : inductive.Ind} {generated : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {idx : alloc.vec.Vec U32}
    (hfirst : inds.val[0]? = some first)
    (hmay : inductive.may_have_nested cur inds ctors .Generated = .ok true)
    (hrun : generateNestedReply reply cur checks inds ctors recnames .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    Nonempty (NestedPublicCalls reply cur checks inds ctors recnames first) := by
  unfold generateNestedReply at hrun
  rw [hmay] at hrun
  simp only [bind_ok, ↓reduceIte] at hrun
  obtain ⟨⟨opened, input1, checks1⟩, opening, hrun⟩ := bind_eq_ok hrun
  cases opened with
  | Err err => cases Result.ok_injective hrun
  | Ok start =>
    obtain ⟨⟨discovered, nst, input2⟩, replaced, hrun⟩ := bind_eq_ok hrun
    cases discovered with
    | Err err => cases Result.ok_injective hrun
    | Ok u =>
      cases u
      obtain ⟨ordered, orderEq, hrun⟩ := bind_eq_ok hrun
      cases ordered with
      | Err err => cases Result.ok_injective hrun
      | Ok order =>
        simp only at hrun
        split at hrun
        · obtain ⟨_, _, hrun⟩ := bind_eq_ok hrun
          cases Result.ok_injective hrun
        next hNonzero =>
          obtain ⟨nst', counted, hrun⟩ := bind_eq_ok hrun
          obtain ⟨⟨allocated, input3⟩, allocation, hrun⟩ := bind_eq_ok hrun
          cases allocated with
          | Err err => cases Result.ok_injective hrun
          | Ok names =>
            obtain ⟨aux, recmap⟩ := names
            obtain ⟨⟨callback, input4, cap⟩, savedEq, hrun⟩ := bind_eq_ok hrun
            cases callback with
            | Err err => cases Result.ok_injective hrun
            | Ok data =>
              obtain ⟨rec, refl, res, indexes, restored⟩ := data
              have captured := with_saved_decls_gen_aux_reply_capture savedEq
              have savedEq' := savedEq.trans (congrArg (fun c => Result.ok
                (core.result.Result.Ok (rec, refl, res, indexes, restored), input4, c)) captured)
              obtain ⟨⟨rank, input5⟩, zero, hrun⟩ := bind_eq_ok hrun
              cases rank with
              | Err err => cases Result.ok_injective hrun
              | Ok u =>
                cases u
                obtain ⟨freshChecks, reset, hrun⟩ := bind_eq_ok hrun
                obtain ⟨⟨formers, input6⟩, declareFormers, hrun⟩ := bind_eq_ok hrun
                obtain ⟨mapped, map, hrun⟩ := bind_eq_ok hrun
                cases formers with
                | Err err =>
                  obtain ⟨_, _, map⟩ := bind_eq_ok map
                  cases Result.ok_injective map
                  cases Result.ok_injective hrun
                | Ok u =>
                  cases u
                  cases Result.ok_injective map
                  obtain ⟨⟨original, input7, store7⟩, originalCtors, hrun⟩ := bind_eq_ok hrun
                  obtain ⟨mapped, map, hrun⟩ := bind_eq_ok hrun
                  cases original with
                  | Err err =>
                    obtain ⟨_, _, map⟩ := bind_eq_ok map
                    cases Result.ok_injective map
                    cases Result.ok_injective hrun
                  | Ok u =>
                    cases u
                    cases Result.ok_injective map
                    obtain ⟨⟨occurrence, input8, store8⟩, occurrences, hrun⟩ := bind_eq_ok hrun
                    obtain ⟨mapped, map, hrun⟩ := bind_eq_ok hrun
                    cases occurrence with
                    | Err err =>
                      obtain ⟨_, _, map⟩ := bind_eq_ok map
                      cases Result.ok_injective map
                      cases Result.ok_injective hrun
                    | Ok u =>
                      cases u
                      cases Result.ok_injective map
                      obtain ⟨readFirst, readEq, hrun⟩ := bind_eq_ok hrun
                      have firstEq : readFirst = first :=
                        Option.some.inj ((Layered.Nbe.slice_index_usize_eq readEq).symm.trans hfirst)
                      subst readFirst
                      obtain ⟨⟨declared, input9⟩, declareCtors, hrun⟩ := bind_eq_ok hrun
                      obtain ⟨mapped, map, hrun⟩ := bind_eq_ok hrun
                      cases declared with
                      | Err err =>
                        obtain ⟨_, _, map⟩ := bind_eq_ok map
                        cases Result.ok_injective map
                        cases Result.ok_injective hrun
                      | Ok u =>
                        cases u
                        exact ⟨⟨input1, input2, input3, input4, input5, input6, input7, input8, input9,
                          checks1, cap.1, freshChecks, store7, store8, start, nst, nst', order, aux, recmap,
                          rec, refl, res, indexes, restored, opening, replaced, orderEq, hNonzero, counted,
                          allocation, savedEq', zero, reset, declareFormers, originalCtors, occurrences,
                          declareCtors⟩⟩

set_option maxHeartbeats 4000000 in
/-- N5 supplies the seed references and excludes auxiliary aliases in the submitted constructor
types. These two facts discharge the guard on N3’s nested constructor layout. -/
private theorem block_nested_through_public {reply : env.Environment → DeclMapReply} {s₁ cur out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks outStore : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} (rs : List Model.Row)
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hmay : inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok true)
    (hrun : generateNestedReply reply cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    ∃ (seeds : List (List (DExpr SessionHead))) (reg : Registry) (priv : Nat → Model.Name)
      (roots : BlockExpandedRoots b reg) (trees : BlockOpenedCtors roots)
      (unary binary : List Model.Name) (P : List OpenBinderT),
      BlockSeedRefs (logical k.entries) b seeds ∧ BlockPublicCtorAuxFree b reg priv ∧
        BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees := by
  let is := alloc.vec.Vec.deref inds
  let cs := alloc.vec.Vec.deref ctors
  let ns := alloc.vec.Vec.deref recnames
  have nvals : ns.val = recnames.val := vec_deref_val recnames
  have recNames0 : BlockPrimaryRecNames cur ns b := by
    simpa only [BlockPrimaryRecNames, nvals] using hfront.recnames
  change generateNestedReply reply cur checks is cs ns .Generated = _ at hrun
  have hden : DenotesBlockInputs cur is.val cs.val header b := by simpa only [is, cs, vec_deref_val] using hfront.denotes
  have hfresh : BlockStageFresh g is cs List.nil := by
    refine ⟨?_, ?_⟩
    · simpa only [BlockStageFresh, List.append_nil] using (List.nodup_append.mp hfront.fresh.1).1
    · intro n hn
      exact hfront.fresh.2 n (List.mem_append.mpr (.inl (by simpa only [List.append_nil] using hn)))
  have hsafeb : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true := by
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨i, hi, hsig⟩ := forall₂_mem_right' hden.2.2.2.2.2.2.2.2 ht
    have hu := (hfront.inputs.2.2.1 i hi).1
    rw [← hsig.2.2.2.2.2.2.2.1, hu]
    simp only [Bool.not_false, Bool.true_and, List.all_eq_true]
    intro c hc
    obtain ⟨p, hp, hd⟩ := forall₂_mem_right' hsig.2.2.2.2.2.2.2.2 hc
    have hm : p.1 ∈ cs.val := List.mem_of_mem_filter (List.fst_mem_of_mem_zipIdx hp)
    rw [← hd.2.2.2.2.2.2.2, (hfront.inputs.2.2.2 _ hm).1]
    rfl
  have headerParams : header.ps.val = first.d.params.val := by
    have hf := hfront.inputs.2.1
    change is.val[0]? = some first at hf
    cases hi : is.val with
    | nil => simp [hi] at hf
    | cons hd rest =>
      rw [hi, List.getElem?_cons_zero] at hf
      cases hf
      exact hden.2.2.2.2.1 first rest hi
  have hps : List.Forall₂ (DenotesName cur) header.ps.val ps := by
    rw [headerParams]
    exact hfront.params.2
  have hhdr : BlockHeaderWF cur header := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hden.2.2.1]
      intro n hn
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      exact (hfront.inputs.1.1 i hi).2.1.1
    · rw [headerParams]
      exact (hfront.inputs.1.1 _ (List.mem_of_getElem? hfront.inputs.2.1)).2.1.2.1
    · intro l hl
      obtain ⟨p, _, hp⟩ := forall₂_mem_right' hden.2.2.2.2.2.1 hl
      exact hfront.stage.phys.terms.levels.mem.some_lt hp
  obtain ⟨unary, binary, hGadgets, _⟩ := block_flat_front_gadgets hrep hfront.stage
  obtain ⟨calls⟩ := nested_public_calls hfront.inputs.2.1 hmay hrun
  obtain ⟨input1, input2, input3, input4, input5, input6, input7, input8, input9, checks1, checks4,
    freshChecks, store7, store8, start, nst, nst', order, aux, recmap, rec, refl, res, indexes, restored,
    opening, replaced, orderEq, hNonzero, counted, allocation, savedEq', zero, reset, declareFormers,
    originalCtors, occurrences, declareCtors⟩ := calls
  clear hrun
  obtain ⟨stage2, nst2, closedI2, closedC2, safe2, univs2, np2, levels2, gadgets2,
    ninds2, take2, cPrefix2, _, absent2, containers, seeds, reg, roots, priv, ctorNames, P,
    reg2, primaryRoots, seedShape, scope2, cone2, discovery2, pLen, pOrder, params2,
    primary2, _, dims2⟩ :=
    block_stage_discover (rs := rs) hsp hrep hinv hfront.stage hfront.inputs.1 hhdr
      hden (by simpa only [is, vec_deref_val] using hfront.closed.1)
      (by simpa only [cs, vec_deref_val] using hfront.closed.2) hps hsafeb
      (fun c hc => (hfront.inputs.2.2.2 c hc).2.2) hfresh
      (by simpa only [is, cs, vec_deref_val] using hfront.nestedFree) hGadgets opening replaced
  have nstNonempty : nst.mapping.val ≠ List.nil := by
    intro he
    apply hNonzero
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, he]
  have regNonempty : reg ≠ List.nil := by
    intro he
    apply nstNonempty
    exact List.length_eq_zero_iff.mp (by simpa [he] using reg2.1)
  obtain ⟨g1, phys1, openedWF⟩ := nested_new_stage_phys hfront.stage.toPhys hfront.inputs.1 opening
  obtain ⟨g2, _, _⟩ := nested_replace_ctors_stage_phys phys1 (openedWF _ rfl) replaced
  have g12 := g1.trans g2
  have inputs2 := block_flat_inputs_mono hfront.stage.phys stage2.phys g12 hfront.inputs
  have names12 := arenaLen_le_of_extends hfront.stage.phys.keys.tables.1
    stage2.phys.keys.tables.1 g12.2.2.2.2.1
  have recBounds (n : U32) (hn : n ∈ ns.val) : n.val < arenaLen input2.env.names := by
    have hi : ∃ j : Fin b.types.length, ns.val[j.val]? = some n := by
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hn
      have hb : j < b.types.length := recNames0.1 ▸ (List.getElem?_eq_some_iff.mp hj).1
      exact ⟨⟨j, hb⟩, hj⟩
    obtain ⟨j, hj⟩ := hi
    obtain ⟨m, hm, hd⟩ := recNames0.2 j
    rw [hj] at hm
    cases hm
    have hkey : n.val < arenaLen cur.env.name_keys := by
      cases hd <;> exact hfront.stage.phys.keys.tables.2.1.some_lt ‹_›
    exact (by simpa only [hfront.stage.phys.keys.tables.2.2.1] using hkey : n.val < arenaLen cur.env.names).trans_le names12
  have recNames2 : BlockPrimaryRecNames input2 ns b := by
    refine ⟨recNames0.1, fun j => ?_⟩
    obtain ⟨n, hn, hd⟩ := recNames0.2 j
    exact ⟨n, hn, hd.mono g12⟩
  have recFresh2 : ∀ n ∈ ns.val, ∀ nm, DenotesName input2 n nm → FreshName k.entries nm := by
    intro n hn nm hd
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hn
    have hb : j < b.types.length := recNames0.1 ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨m, hm, hdm⟩ := recNames0.2 ⟨j, hb⟩
    rw [hj] at hm
    cases hm
    have equal := DenotesName.functional hd (hdm.mono g12)
    subst nm
    exact hfront.freshModel n
      (List.mem_append.mpr (.inr (by simpa only [nvals] using hn))) _ hdm (by simp)
  have primaryAs2 : BlockPrimaryFormersDenote input2 is b := by
    have h := block_flat_primary_mono g12 hfront.primary
    simpa [BlockPrimaryFormersDenote, is, ← ninds2] using h
  let Q := BlockSeedRefs (logical k.entries) b seeds
  obtain ⟨stage3, nst3, closedI3, closedC3, safe3, univs3, np3, levels3, gadgets3,
    reg3, absent3, scope3, cone3, group3, params3, take3, recNames3, auxNames, recLength, _, _, _, recMap⟩ :=
    block_stage_group_names (recnames := ns) (Q := Q) stage2 nst2 closedI2 absent2 scope2 cone2 closedC2
      reg2 nstNonempty (fun h => (discovery2 h).1) (fun h => (discovery2 h).2.1)
      params2 primaryAs2 ⟨ninds2, take2⟩ cPrefix2 safe2 univs2 np2 levels2 gadgets2
      (by simpa only [BlockStageFresh, is, cs, ns, vec_deref_val] using hfront.fresh)
      recNames2 recFresh2 orderEq counted allocation
  obtain ⟨g3, _, _, _, _⟩ :=
    nested_recursor_names_stage_phys stage2.toPhys nst2
      (fun i hi => (inputs2.1.1 i hi).2) recBounds counted allocation
  have g13 := g12.trans g3
  have primary3 : BlockPrimaryFormersDenote input3 (alloc.vec.Vec.deref nst'.inds) b := by
    unfold BlockPrimaryFormersDenote
    rw [vec_deref_val, take3]
    have h := block_flat_primary_mono g13 hfront.primary
    simp only [BlockPrimaryFormersDenote, vec_deref_val, ← ninds2, List.take_length] at h
    rw [List.forall₂_map_left_iff]
    simpa only [is, vec_deref_val] using h
  have dimsAt {z : parse.Input} {zr : U32 → Option env.Decl}
      (hz : RepPhysFailed z zr) (grow : ArenasExtend input2 z) :
      Q → BlockAtHosts k b sp rs (fun host ν => BlockContainerDimensions host ν roots z nst') := by
    intro q refs host ν hosts stable fresh
    have ht := (terms_prefix_lens stage2.phys.terms hz.terms grow.1).1
    have hl := arenaLen_le_of_extends stage2.phys.terms.levels.mem hz.terms.levels.mem grow.2.2.2.1
    exact block_nested_dims_mono counted ht hl (dims2 q refs host ν hosts stable fresh)
  obtain ⟨stage4, g4, nst4, scope4, _, mappingDistinct, resBound4, recTrue, idxLen, idxBounds4,
    levels4, gadgets4, saved, ev, generatedAt, scratchGen, expFirst, expNames, fullIdx,
    generatedRaw, resultU, indexLevels, trees, onlyProp, kFlag, recPs, elim, genP, sorts,
    restoredModel, pkg, resolve, _, _, _, _, _, _, _, result4, _, _, pLen4, pOrder4, params4, layout4, _, _, _⟩ :=
    block_stage_auxiliary hsp stage3 hrep hinv (hreply _) nst3 closedI3 closedC3
      (fun h => (discovery2 h).2.2) reg3 regNonempty primary3 primaryRoots absent3 scope3
      cone3 (fun h => (group3 h).2) params3 ⟨pLen, pOrder⟩ ⟨ninds2, take3⟩
      (block_flat_inputs_mono hfront.stage.phys stage3.phys g13 hfront.inputs).1
      safe3 hfront.universes univs3 np3 levels3 gadgets3 recNames3 auxNames recLength recMap
      (dimsAt stage3.phys g3) savedEq'
  obtain ⟨shape5, g5, back5, stage5⟩ :=
    check_zero_rank_restores_stage stage4 nst4.terms mappingDistinct resBound4 zero
  have g45 := g4.trans g5
  have g15 := g13.trans g45
  have names45 : arenaLen input4.env.names ≤ arenaLen input5.env.names := by
    rw [shape5]
  have levels45 := arenaLen_le_of_extends stage4.phys.terms.levels.mem
    stage5.phys.terms.levels.mem g5.2.2.2.1
  have nst5 := nst4.grow_bounds (terms_prefix_lens stage4.phys.terms stage5.phys.terms g5.1).1
    levels45 names45
  have gadgets5 : BlockStageGadgets input5 unary binary := by
    obtain ⟨observed, eq, u, b⟩ := gadgets4
    have env5 : input5.env = input4.env := by rw [shape5]
    have ctx5 : input5.context = input4.context := by rw [shape5]
    have same := gadgets_find_same stage4.phys.terms.store.terms.store
      stage5.phys.terms.store.terms.store stage4.phys.terms.levels.mem
      stage5.phys.terms.levels.mem g5 back5 env5 ctx5
    exact ⟨observed, same.symm.trans eq, u.imp (fun _ _ h => h.mono g5),
      b.imp (fun _ _ h => h.mono g5)⟩
  subst rec
  obtain ⟨_, _, _, _, _, _, _, hSeedRefs, hAuxFree, _⟩ :=
    block_stage_public (trees := trees) hsp stage5 hrep hinv nst5
      (block_nested_registry_mono g45 reg3 params3) (block_nested_scope_mono g5 scope4)
      absent3 safe3 (univs3.imp fun _ _ h => h.mono g45) np3
      (levels4.imp fun _ _ h => h.mono g5) gadgets5
      (params4.imp fun _ _ h => ⟨h.1.mono g5, h.2.imp (fun _ ht => ⟨ht.1, ht.2.mono g5⟩)⟩)
      ⟨pLen4, pOrder4⟩ (block_flat_inputs_mono hfront.stage.phys stage5.phys g15 hfront.inputs)
      (fun i hi => termClosed_mono (hfront.closed.1 i (by simpa only [is, vec_deref_val] using hi)) g15.2.2.1)
      (fun c hc => termClosed_mono (hfront.closed.2 c (by simpa only [cs, vec_deref_val] using hc)) g15.2.2.1)
      (block_nested_denotes_mono g15 hden) hfresh
      hden.2.2.1 (idxLen.trans ninds2.symm) (result4.mono g5) hfront.universes
      (fun l hl => (idxBounds4 l hl).trans_le levels45)
      (dimsAt stage5.phys (g3.trans g45)) reset declareFormers originalCtors
      occurrences declareCtors
  have seedsOK := hSeedRefs seeds seedShape
  exact ⟨seeds, reg, priv, roots, trees, unary, binary, P, seedsOK, hAuxFree,
    layout4 seedsOK hAuxFree⟩

end NestedPublicRoute

/-- m3-inductive §2.2 nested route (S1 `true`, then N1–N6): composes `block_stage_discover`,
`block_stage_group_names`, `block_stage_auxiliary` under the during-save invariant, `check_zero_rank_restores_stage`
(N4), `block_stage_public` and `block_stage_install_restored`, choosing the private names per host (§2.5). -/
private theorem block_route_nested {reply : env.Environment → DeclMapReply} {s₁ cur out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks outStore : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hmay : inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok true)
    (hrun : generateNestedReply reply cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    BlockRouteOk s₁ k g ctr sp inds ctors header b first generated recursive reflexive nested result idx
      out outStore := by
  sorry

/-- Extraction unfolding of `generateNestedReply` on the flat branch: `may_have_nested` answered `false` and
`generate` returned the package with `nested = 0`. -/
theorem generate_nested_reply_flat {reply : env.Environment → DeclMapReply} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {idx : alloc.vec.Vec U32}
    (hmay : inductive.may_have_nested input inds ctors .Generated = .ok false)
    (hrun : generateNestedReply reply input checks inds ctors recnames .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    nested = 0#usize ∧
    inductive.generate input checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore) := by
  unfold generateNestedReply at hrun
  rw [hmay] at hrun
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨⟨r, input1, checks1⟩, hgen, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  cases r with
  | Ok val =>
    obtain ⟨generated', recursive', reflexive', result', idx'⟩ := val
    cases Result.ok_injective hrun
    exact ⟨rfl, hgen⟩
  | Err e =>
    cases Result.ok_injective hrun

/-- The routes (§2.2): an accepted `generate_nested` after S0 gives `BlockRouteOk`. Splits on `may_have_nested`. -/
private theorem block_route_ok {reply : env.Environment → DeclMapReply} {s₁ cur out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks outStore : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : generateNestedReply reply cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    BlockRouteOk s₁ k g ctr sp inds ctors header b first generated recursive reflexive nested result idx
      out outStore := by
  have hmay : ∃ m, inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      .Generated = .ok m := by
    unfold generateNestedReply at hrun
    obtain ⟨m, hm, _⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
    exact ⟨m, hm⟩
  obtain ⟨m, hm⟩ := hmay
  cases m with
  | false =>
    obtain ⟨rfl, hgen⟩ := generate_nested_reply_flat hm hrun
    exact block_route_flat hfront hrep hinv hsp hm hgen
  | true => exact block_route_nested hfront hrep hinv hsp hreply hm hrun

/-- m3-inductive §2.2 S7 (`inductive.rs:816-818`): `install_inductive_metadata` overwrites the provisional former
rows by the final ones at the same names, and `validate_all` accepts every row the block installed. With the
entry `Rep` for the positive clauses of `Rep` that read the fields `BlockInputFrame` keeps (the jobs, the pool, the
fingerprints, …) and the stage invariant's frame for the rest, this gives freshness and
`ReservedOK` of the installed rows `rs`, arena growth from the represented input, the checker store's holder at the
output, and `Rep` of the model state extended by the checked entry up to the package verdicts that
`return_package_verdicts` writes next. -/
private theorem block_stage_finish {s₁ cur cur' out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used used' : NameSet}
    {front : parse.Input} {frontStore : nbe.Store}
    {generated : alloc.vec.Vec env.Decl} {recStage recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} {rs : List Model.Row}
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k)
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used front frontStore)
    (hmid : BlockStageInv s₁ k g ctr
      (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) cur checks)
    (hframe : BlockInputFrame s₁ cur)
    (hlit : Layered.Session.LiteralAdmission cur) (hentry : EntryPhys cur)
    (hidx : idx.val.length = inds.val.length) (hres : result.val < arenaLen cur.t.u.levels)
    (hidxIn : ∀ lv ∈ idx.val, lv.val < arenaLen cur.t.u.levels)
    (hden : List.Forall₂ (DenotesRow cur)
      (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rs)
    (hgenFresh : ∀ d ∈ generated.val, ∀ nm, DenotesName cur d.«name» nm → FreshName k.entries nm)
    (hnamed : ∀ d ∈ blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val, d.«name».val ≠ 0)
    (hnodup : (rs.map (·.name)).Nodup)
    (hrefs : ∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors), ∀ m, MentionsName cur.t d.ty m →
      ∃ d', rowsAfter g.rows (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) m = some d' ∧
        d'.unsafe_ = false ∧ d'.«partial» = false)
    (hused : ∀ n, used'.Mem n ↔ used.Mem n ∨ ∃ d ∈ generated.val, d.«name» = n)
    (hinstall : inductive.install_inductive_metadata cur (alloc.vec.Vec.deref inds) recursive reflexive nested result
      (alloc.vec.Vec.deref idx) = .ok cur')
    (hvalid : inductive.validate_all cur' used' = .ok (.Ok (), out)) :
    BlockFresh (logical k.entries) (flaggedNames k.entries) rs ∧
    (∀ r ∈ rs, ReservedOK (logical k.entries) r) ∧
    ArenasExtend s₁ out ∧
    HolderOK out.t out.env checks.verdict_known checks.native ∧
    ∃ g' oldVerdicts,
      Rep { out with package_verdicts := oldVerdicts }
        { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-- `return_package_verdicts` writes the checker store's verdicts into the input and changes nothing else. -/
theorem return_package_verdicts_eq {s s' : parse.Input} {checks : nbe.Store}
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    s' = { s with package_verdicts := (checks.verdict_known, checks.native) } := by
  unfold parse.Input.return_package_verdicts at hcall
  obtain ⟨p, hp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold nbe.Store.into_verdicts at hp
  cases Result.ok_injective hp
  cases Result.ok_injective hcall
  rfl

/-- m3-inductive §2.1–2.5, the witness assembly: S0 (`block_stage_front`), the routes (`block_route_ok`), S7
(`block_stage_finish`) and `return_package_verdicts_rep` give the conclusions of `check_block_reply_safe_run` at
the spelled list `sp` of the names resolving in `logical k.entries`. -/
private theorem check_block_reply_safe_assembly {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ (rs : List Model.Row) (sp : List Model.Name) (syn : Model.BlockSyn b) (g' : RepGhost),
      sp ⊆ Model.spelledNames ∧
      (∀ nm, nm ∈ Model.spelledNames → (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp) ∧
      Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
      (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
      Model.BlockLayoutPos (Model.logical k.entries) b syn rs ∧
      BlockAtHosts k b sp rs (fun P ν =>
        Nonempty (BlockEv P (b.rename ν)
          ((syn.keep fun n => (coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨(.inductive b.params b.types), rs, true, sp⟩] } g' ctr := by
  classical
  let sp := Model.spelledNames.filter fun nm => decide (∃ r ∈ Model.logical k.entries, r.name = nm)
  have hsp : BlockStageSpells k sp :=
    ⟨fun nm hm => (List.mem_filter.mp hm).1,
     fun nm hm hr => List.mem_filter.mpr ⟨hm, decide_eq_true hr⟩⟩
  unfold checkBlockReply at hrun
  obtain ⟨⟨checks, taken⟩, htake, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  obtain ⟨⟨result, checked, checks'⟩, hcheck, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  obtain ⟨returned, hreturn, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
  obtain ⟨first, recs, input1, input3, input4, input5, used, used', recnames, generated, recursive, reflexive,
    nested, resLevel, idx, hfirst, hrecs, hclosed, hlit, hreserve, hmeta, hctorp, hnested, hrecn, hcheckrec,
    hgen, hused, hinstall, hvalid⟩ := check_block_with_store_reply_accepted hcheck
  obtain ⟨ps, hfront⟩ := block_stage_front hrep hinv htake hwf hhdr hden hidC hord hsafe hfirst hrecs hclosed hlit
    hreserve hmeta hctorp hnested hrecn hcheckrec
  obtain ⟨recStage, syn, rs, hmid, hframe, hlitR, hentryR, hidx, hres, hidxIn, hrows, -, -, -, hpos, hgenFresh, hnamed, hrefs,
    hhosts, hcone⟩ :=
    block_route_ok (sp := sp) hfront hrep hinv hsp hreply hgen
  obtain ⟨hfresh, hreserved, hext, hholder, g', pv, hrep'⟩ :=
    block_stage_finish (sp := sp) hrep hinv hfront hmid hframe hlitR hentryR hidx hres hidxIn hrows hgenFresh hnamed
      hpos.2.2.2.2.2.2.2.1 hrefs hused hinstall hvalid
  refine ⟨rs, sp, syn, g', hsp.1, hsp.2, hfresh, hreserved, hpos, hhosts, hcone, ?_, ?_⟩
  · rw [return_package_verdicts_eq hreturn]
    exact Layered.Sim.ArenasExtend.trans hext arenasExtend_of_packageVerdicts
  · exact return_package_verdicts_rep (oldVerdicts := pv) hrep' hholder hreturn

end BlockAssembly

/-! ### `add_typed`, top down (`stateful-layer-m3-inductive.md` §1.1, §1.6, §2, paper-repin) -/

private theorem param_levels_loop_phys :
    ∀ (iter : core.slice.iter.Iter U32) (u : term.Universes) (acc : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × term.Universes),
      term.Universes.param_levels_loop iter u acc = .ok out →
      ∀ (s : parse.Input) (rows : U32 → Option env.Decl),
        s.t.u = u → RepPhysFailed s rows →
        (∀ p ∈ sliceRest iter, p.val < arenaLen s.env.names) →
        let s' := { s with t := { s.t with u := out.2 } }
        RepPhysFailed s' rows ∧ ArenasExtend s s' := by
  partial_induct term.Universes.param_levels_loop
  intro loop ih iter u acc out call s rows same phys names
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, rest⟩ := slice_next_rest next
  cases o with
  | none =>
    cases Result.ok_injective call
    cases s
    cases same
    exact ⟨phys, ArenasExtend.refl _⟩
  | some p =>
    obtain ⟨⟨l, u'⟩, intern, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨acc', _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have order : sliceRest iter = p :: sliceRest iter' := by
      cases h : sliceRest iter with
      | nil => simp [h] at head
      | cons q qs =>
        rw [h] at head rest
        simp only [List.head?_cons, Option.some.injEq] at head
        rw [← head, rest]
        rfl
    let t' : term.Terms := { s.t with u := u' }
    let s' : parse.Input := { s with t := t' }
    have level : term.Terms.level s.t (.Param p) = .ok (l, t') := by
      unfold term.Terms.level
      rw [same, intern]
      simp only [bind_ok]
      rfl
    have pBound : p.val < arenaLen s.env.names := names p (by rw [order]; exact List.mem_cons_self)
    obtain ⟨terms, termNames, pre, _⟩ := terms_level_phys_frame (u := .Param p) phys.terms phys.termNames pBound level
    obtain ⟨_, backing⟩ := terms_level_backing level
    have envBacking : EnvBackingKept s.env s'.env :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have unpacked : InputUnpacked s' := InputUnpacked.of_backing phys.unpacked envBacking backing
    have unleased : Unleased s' := Unleased.of_backing phys.unleased envBacking backing
    have handles := envHandlesIn_mono_terms phys.terms.store.terms.store terms.store.terms.store
      phys.terms.levels.mem terms.levels.mem phys.envHandles pre
    have phys' : RepPhysFailed s' rows :=
      ⟨phys.envRows, phys.keys, terms, termNames, phys.envNames, handles, phys.quotValid,
        unpacked, phys.freshBase, phys.compactNone, unleased, phys.depsTail, phys.hintBasesUnpacked⟩
    have extend := arenasExtend_of_prefix_wf phys phys' pre (NamesPrefix.refl _)
    obtain ⟨final, tail⟩ := ih iter' u' acc' out call s' rows rfl phys'
      (fun q hq => names q (by rw [order]; exact List.mem_cons_of_mem _ hq))
    exact ⟨final, Layered.Sim.ArenasExtend.trans extend tail⟩

private theorem param_levels_phys {s : parse.Input} {t' : term.Terms}
    {ps : Slice U32} {levels : alloc.vec.Vec U32} {rows : U32 → Option env.Decl}
    (phys : RepPhysFailed s rows) (names : ∀ p ∈ ps.val, p.val < arenaLen s.env.names)
    (call : term.Terms.param_levels s.t ps = .ok (levels, t')) :
    RepPhysFailed { s with t := t' } rows ∧ ArenasExtend s { s with t := t' } := by
  unfold term.Terms.param_levels at call
  obtain ⟨⟨out, u⟩, run, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.param_levels at run
  obtain ⟨iter, hiter, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
  apply param_levels_loop_phys _ _ _ _ run s rows rfl phys
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  simpa [sliceRest] using names

/-- The constructor row built from one source constructor at its position in the former's list. -/
private def LoweredCtor (s : parse.Input) (np parent : U32)
    (raw : declaration.Constructor × Nat) (ctor : inductive.Ctor) : Prop :=
  declaration.Signature.into_decl raw.1.signature s .Axiom raw.1.unsafe_ false = .ok (.Ok ctor.d) ∧
  ctor.induct = parent ∧ ctor.index.val = raw.2 ∧ ctor.params.val = np.val ∧
  ctor.fields.val = raw.1.fields.val

private theorem enumerate_ctor_next
    {iter iter' : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter declaration.Constructor)}
    {o : Option (Usize × declaration.Constructor)}
    (call : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorVecIntoIter declaration.Constructor) iter = .ok (o, iter')) :
    (o = none ∧ iter.iter.val = []) ∨
      ∃ c, o = some (iter.count, c) ∧ iter.iter.val = c :: iter'.iter.val ∧
        iter'.count.val = iter.count.val + 1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at call
  obtain ⟨⟨o, rem⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases intoIter_next next with ⟨rfl, empty⟩ | ⟨c, rfl, rest⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨rfl, empty⟩
  · obtain ⟨count, add, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have sum := UScalar.add_equiv iter.count 1#usize
    rw [add] at sum
    simp only [Result.match.ok] at sum
    have one : (1#usize).val = 1 := rfl
    refine .inr ⟨c, rfl, rest, ?_⟩
    change count.val = iter.count.val + 1
    omega

private theorem add_typed_ctor_rows (input : parse.Input) (np : U32) (names : alloc.vec.Vec U32)
    (inds : alloc.vec.Vec inductive.Ind) (tail : alloc.vec.into_iter.IntoIter declaration.Inductive)
    (indices : U32) (unsafeFlag : Bool) (parent : U32) :
    ∀ iter (ctors out : alloc.vec.Vec inductive.Ctor),
      inductive.add_typed_loop0_loop0 iter input np names inds ctors tail indices unsafeFlag parent =
        .ok (.inl out) →
      ∃ added, out.val = ctors.val ++ added ∧
        List.Forall₂ (LoweredCtor input np parent) (iter.iter.val.zipIdx iter.count.val) added := by
  partial_induct inductive.add_typed_loop0_loop0
  intro loop ih iter ctors out call
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases enumerate_ctor_next next with ⟨rfl, empty⟩ | ⟨raw, rfl, order, count⟩
  · cases Result.ok_injective call
    exact ⟨[], by simp, by simp [empty]⟩
  · obtain ⟨r, cast, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨r', hmap, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨s, branch, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases r with
    | Err _ =>
      unfold core.result.Result.map_err at hmap
      obtain ⟨_, _, hmap⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmap
      cases Result.ok_injective hmap
      obtain ⟨_, _, branch⟩ := Leap.Refinement.Fixpoint.bind_eq_ok branch
      cases Result.ok_injective branch
      cases Result.ok_injective call
    | Ok index =>
      unfold core.result.Result.map_err at hmap
      cases Result.ok_injective hmap
      obtain ⟨checked, lower, branch⟩ := Leap.Refinement.Fixpoint.bind_eq_ok branch
      cases checked with
      | Err _ =>
        cases Result.ok_injective branch
        cases Result.ok_injective call
      | Ok d =>
        obtain ⟨i, hi, branch⟩ := Leap.Refinement.Fixpoint.bind_eq_ok branch
        obtain ⟨n, hn, branch⟩ := Leap.Refinement.Fixpoint.bind_eq_ok branch
        obtain ⟨f, hf, branch⟩ := Leap.Refinement.Fixpoint.bind_eq_ok branch
        obtain ⟨ctors', push, branch⟩ := Leap.Refinement.Fixpoint.bind_eq_ok branch
        cases Result.ok_injective branch
        obtain ⟨added, addedEq, rows⟩ := ih iter' ctors' out call
        simp only [lift] at hi hn hf
        cases Result.ok_injective hi
        cases Result.ok_injective hn
        cases Result.ok_injective hf
        let ctor : inductive.Ctor := {
          d := d
          induct := parent
          index := UScalar.cast .Usize index
          params := UScalar.cast .Usize np
          fields := UScalar.cast .Usize raw.fields }
        refine ⟨ctor :: added, ?_, ?_⟩
        · rw [addedEq, Layered.Nbe.vec_push push, List.append_assoc]
          rfl
        · rw [order, List.zipIdx_cons, ← count]
          exact .cons ⟨lower, rfl, (cast_usize_val index).trans (try_from_ok cast).1,
            cast_usize_val np, cast_usize_val raw.fields⟩ rows

/-- One former and its own constructors before the final ordering step. -/
private def LoweredFormer (s : parse.Input) (np : U32) (names : List U32)
    (raw : declaration.Inductive) (group : inductive.Ind × List inductive.Ctor) : Prop :=
  declaration.Signature.into_decl raw.signature s .Axiom raw.unsafe_ false = .ok (.Ok group.1.d) ∧
  group.1.params.val = np.val ∧ group.1.indices.val = raw.indices.val ∧
  group.1.all.val = names ∧
  group.1.ctors.val = raw.constructors.val.map (·.signature.name) ∧
  List.Forall₂ (LoweredCtor s np raw.signature.name) raw.constructors.val.zipIdx group.2

private theorem block_header_err_state {s s' : parse.Input} {inds : Slice inductive.Ind}
    {err : error_ast.Error error.Diagnostic}
    (call : inductive.block_header s inds = .ok (.Err err, s')) : s' = s := by
  unfold inductive.block_header at call
  obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    exact (Prod.mk.inj (Result.ok_injective call)).2.symm
  · iterate 5 obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1

private theorem add_typed_reply_rows (reply : env.Environment → DeclMapReply)
    (s : parse.Input) (np : U32) (names : alloc.vec.Vec U32) :
    ∀ iter (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (out : parse.Input),
      addTypedLoop0Reply reply iter s np names inds ctors = .ok (r, out) →
      (∃ err, r = .Err err ∧ out = s) ∨
      ∃ (groups : List (inductive.Ind × List inductive.Ctor))
        (allInds : alloc.vec.Vec inductive.Ind) (allCtors : alloc.vec.Vec inductive.Ctor)
        (header : inductive.BlockHeader) (afterHeader : parse.Input),
        List.Forall₂ (LoweredFormer s np names.val) iter.val groups ∧
        allInds.val = inds.val ++ groups.map Prod.fst ∧
        allCtors.val = ctors.val ++ groups.flatMap Prod.snd ∧
        inductive.block_header s (alloc.vec.Vec.deref allInds) = .ok (.Ok header, afterHeader) ∧
        ((∃ err, r = .Err err ∧ out = afterHeader) ∨
          ∃ ordered, inductive.ordered_ctors (alloc.vec.Vec.deref allInds) allCtors = .ok (.Ok ordered) ∧
            checkBlockReply reply afterHeader allInds ordered header .Generated = .ok (r, out)) := by
  partial_induct addTypedLoop0Reply
  intro loop ih iter inds ctors r out call
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases intoIter_next next with ⟨rfl, empty⟩ | ⟨raw, rfl, order⟩
  · obtain ⟨⟨hdr, afterHeader⟩, hhdr, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases hdr with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inl ⟨err, rfl, block_header_err_state hhdr⟩
    | Ok header =>
      obtain ⟨sorted, hsort, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      refine .inr ⟨[], inds, ctors, header, afterHeader, ?_, by simp, by simp, hhdr, ?_⟩
      · rw [empty]; exact .nil
      · cases sorted with
        | Err err =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          exact .inl ⟨err, rfl, rfl⟩
        | Ok ordered => exact .inr ⟨ordered, hsort, call⟩
  · obtain ⟨i, hi, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨mapped, hmap, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨ctorNames, hnames, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨checked, lower, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases checked with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inl ⟨err, rfl, rfl⟩
    | Ok d =>
      obtain ⟨params, hp, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨indices, hx, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨allNames, hallNames, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨inds', push, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨cs, hcs, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨enumerated, henum, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      obtain ⟨res, hres, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases res with
      | inr err =>
        obtain ⟨err, rfl⟩ := add_typed_ctors_err _ _ _ _ _ _ _ _ _ _ _ hres
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact .inl ⟨err, rfl, rfl⟩
      | inl ctors' =>
        rcases ih iter' inds' ctors' r out call with refused | lowered
        · exact .inl refused
        · obtain ⟨groups, allInds, allCtors, header, afterHeader, hf, heI, heC, hhdr, next⟩ := lowered
          unfold alloc.vec.IntoIteratorVec.into_iter at hcs
          cases Result.ok_injective hcs
          simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
            core.iter.traits.iterator.Iterator.enumerate.default] at henum
          cases Result.ok_injective henum
          obtain ⟨added, addedEq, ctorRows⟩ := add_typed_ctor_rows _ _ _ _ _ _ _ _ _ _ _ hres
          simp only [lift] at hp hx
          cases Result.ok_injective hp
          cases Result.ok_injective hx
          rw [vec_clone_ok (fun _ => rfl)] at hallNames
          cases Result.ok_injective hallNames
          let former : inductive.Ind := {
            d := d
            params := UScalar.cast .Usize np
            indices := UScalar.cast .Usize raw.indices
            ctors := ctorNames
            nested := 0#usize
            recursive := false
            reflexive := false
            all := names }
          refine .inr ⟨(former, added) :: groups, allInds, allCtors, header, afterHeader, ?_, ?_, ?_, hhdr, next⟩
          · rw [order]
            refine .cons ⟨lower, cast_usize_val np, cast_usize_val raw.indices, rfl, ?_, ctorRows⟩ hf
            unfold core.slice.Slice.iter at hi
            cases Result.ok_injective hi
            simp only [core.iter.traits.iterator.Iterator.map.default] at hmap
            cases Result.ok_injective hmap
            have mapped := collect_map_slice (g := fun c : declaration.Constructor => c.signature.name)
              (fun _ _ => ⟨(), rfl⟩) hnames
            simpa [former, sliceRest, alloc.vec.Vec.deref] using mapped
          · rw [heI, Layered.Nbe.vec_push push, List.append_assoc]
            rfl
          · rw [heC, addedEq, List.append_assoc]
            rfl

/-- If the generated block fails before name reservation, no declaration-map reply is used. -/
private theorem lowered_block_reservation {reply : env.Environment → DeclMapReply}
    {s₀ s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (core : IndFailCore s₀ k g ctr s)
    (call : checkBlockReply reply s inds ctors header .Generated = .ok (r, out)) :
    (∃ err, r = .Err err ∧ IndFailCore s₀ k g ctr out) ∨
      (blockNames inds.val ctors.val ([] : List inductive.Rec)).Nodup := by
  unfold checkBlockReply at call
  obtain ⟨⟨checks, taken⟩, htake, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨⟨res, mid, rest⟩, checked, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨returned, hreturn, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have hcore := (take_package_store_frame core htake).2.2.2.1
  unfold checkBlockWithStoreReply at checked
  obtain ⟨closed, _, checked⟩ := Leap.Refinement.Fixpoint.bind_eq_ok checked
  cases closed with
  | Err err =>
    cases Result.ok_injective checked
    exact .inl ⟨err, rfl, (return_package_verdicts_frame hcore hreturn).2⟩
  | Ok _ =>
    obtain ⟨⟨literals, input₁⟩, hlits, checked⟩ := Leap.Refinement.Fixpoint.bind_eq_ok checked
    have core₁ : IndFailCore s₀ k g ctr input₁ := by
      obtain ⟨sp, rfl⟩ := check_block_literals_spk hlits
      obtain ⟨unfailed, grows, rows, phys, forward, marks, caches⟩ := hcore
      refine ⟨unfailed, grows, rows, phys.of_stringPackage, ?_,
        { marks with views := marks.views.congr rfl rfl }, ⟨caches.baseHolder, caches.constant⟩⟩
      intro row mem
      obtain ⟨n, raw, present, den⟩ := forward row mem
      exact ⟨n, raw, present, den.mono (show ArenasExtend taken { taken with string_package := sp } from
        ArenasExtend.refl taken)⟩
    cases literals with
    | Err err =>
      cases Result.ok_injective checked
      exact .inl ⟨err, rfl, (return_package_verdicts_frame core₁ hreturn).2⟩
    | Ok _ =>
      obtain ⟨choice, selected, checked⟩ := Leap.Refinement.Fixpoint.bind_eq_ok checked
      obtain ⟨empty, hempty, selected⟩ := Leap.Refinement.Fixpoint.bind_eq_ok selected
      obtain ⟨reserved, hreserve, selected⟩ := Leap.Refinement.Fixpoint.bind_eq_ok selected
      cases reserved with
      | Err err =>
        cases Result.ok_injective selected
        cases Result.ok_injective checked
        exact .inl ⟨err, rfl, (return_package_verdicts_frame core₁ hreturn).2⟩
      | Ok used =>
        simp only [lift, Array.to_slice] at hempty
        cases Result.ok_injective hempty
        exact .inr (by simpa [alloc.vec.Vec.deref, Std.Array.empty, Slice.from_val, blockNames] using
          (reserve_names_sound hreserve).1)

private theorem lowered_axiom_bounds {s : parse.Input} {rows : U32 → Option env.Decl}
    {raw : declaration.Signature} {u : Bool} {d : env.Decl}
    (phys : RepPhysFailed s rows)
    (call : declaration.Signature.into_decl raw s .Axiom u false = .ok (.Ok d)) :
    DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d ∧ d.name = raw.name ∧
      d.params.val.Nodup ∧ d.identity = none := by
  obtain ⟨same, _, _, kind, _, _, hname, hparams, nodup, hty⟩ := into_decl_ok call
  have identity := (signature_into_decl_ok call).2.2.2.2.2.2.1
  have nameBound := let ⟨_, cell⟩ := hname; phys.keys.tables.1.some_lt cell
  have paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names := fun p hp =>
    let ⟨_, cell⟩ := hparams p hp; phys.keys.tables.1.some_lt cell
  have typeBound := let ⟨_, cell⟩ := hty; phys.terms.store.terms.store.packed.some_lt cell
  refine ⟨⟨typeBound, ?_⟩, ⟨nameBound, paramsBound, ?_⟩, same, nodup, identity⟩ <;> rw [kind] <;> trivial

private theorem lowered_group_names {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    (groups.map fun g => g.1.d.name) = source.map (·.signature.name) := by
  induction lowered with
  | nil => rfl
  | cons lowered _ ih =>
    simp only [List.map_cons, (into_decl_ok lowered.1).1, ih]

private theorem lowered_group_ctor_names {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    groups.flatMap (fun g => g.1.ctors.val) = (groups.flatMap Prod.snd).map (·.d.name) := by
  induction lowered with
  | nil => rfl
  | @cons raw group raws groups first others ih =>
    have aligned := List.Forall₂.imp
      (S := fun (pair : declaration.Constructor × Nat) (c : inductive.Ctor) =>
        pair.1.signature.name = c.d.name) (fun _ _ h => (into_decl_ok h.1).1.symm)
      first.2.2.2.2.2
    have groupNames : raw.constructors.val.map (·.signature.name) = group.2.map (·.d.name) := by
      have namesEq : ∀ {xs ys}, List.Forall₂
          (fun (pair : declaration.Constructor × Nat) (c : inductive.Ctor) => pair.1.signature.name = c.d.name) xs ys →
          xs.map (fun p => p.1.signature.name) = ys.map (·.d.name) := by
        intro xs ys h
        induction h with
        | nil => rfl
        | cons h _ ih => simp only [List.map_cons, h, ih]
      have h := namesEq aligned
      change ((raw.constructors.val.zipIdx).map ((·.signature.name) ∘ Prod.fst)) = _ at h
      rw [← List.map_map, List.zipIdx_map_fst] at h
      exact h
    simp only [List.flatMap_cons, List.map_append, first.2.2.2.2.1, groupNames, ih]

private theorem ctor_position_loop_index (c : inductive.Ctor) :
    ∀ (iter out : core.slice.iter.Iter U32) (start : Usize) (found : Option Usize),
      StdModel.positionLoop (core.iter.traits.iterator.IteratorSliceIter U32)
        inductive.ctor_position.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool iter c start =
          .ok (found, out) →
      start.val + (sliceRest iter).length ≤ Usize.max →
      c.d.name ∈ sliceRest iter →
      ∃ k, found = some k ∧ k.val = start.val + (sliceRest iter).idxOf c.d.name := by
  partial_induct StdModel.positionLoop
  intro loop ih iter out start found call fits member
  beta_reduce at call
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨head, tail⟩ := slice_next_rest next
  cases h : sliceRest iter with
  | nil => simp [h] at member
  | cons nm ns =>
    rw [h] at head tail
    simp only [List.head?_cons, List.tail_cons] at head tail
    subst o
    obtain ⟨⟨keep, c'⟩, tested, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    simp only [inductive.ctor_position.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at tested
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tested)
    by_cases same : nm = c.d.name
    · simp [same] at call
      refine ⟨start, call.1.symm, ?_⟩
      simp [same]
    · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
      have fits' : start.val + (ns.length + 1) ≤ Usize.max := by simpa [h] using fits
      have inc := Leap.Refinement.Models.usize_wrapping_succ_val start
        (len := start.val + (ns.length + 1)) (by omega) fits'
      have mem' : c.d.name ∈ sliceRest iter' := by
        rw [tail]
        simpa [h, Ne.symm same] using member
      obtain ⟨k, hk, index⟩ := ih iter' out _ found call (by rw [tail, inc]; omega) mem'
      refine ⟨k, hk, ?_⟩
      rw [List.idxOf_cons_ne _ same, index, tail, inc]
      omega

private theorem ctor_position_index {order : Slice U32} {c : inductive.Ctor} {found : Option Usize}
    (call : inductive.ctor_position order c = .ok found) (mem : c.d.name ∈ order.val) :
    ∃ k, found = some k ∧ k.val = order.val.idxOf c.d.name := by
  unfold inductive.ctor_position at call
  simp only [core.slice.Slice.iter, bind_ok] at call
  obtain ⟨⟨o, out⟩, hpos, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective call
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position StdModel.position at hpos
  obtain ⟨k, hk, idx⟩ := ctor_position_loop_index c _ _ _ _ hpos
    (by simpa [sliceRest] using order.property) (by simpa [sliceRest] using mem)
  exact ⟨k, hk, by simpa [sliceRest] using idx⟩

private theorem lowered_ctor_keys (order : alloc.vec.Vec U32) :
    ∀ (ctors : List inductive.Ctor) (keys : List (inductive.Ctor × Option Usize))
      (order' : alloc.vec.Vec U32),
      StdModel.mapKeys
        inductive.ordered_ctors.closure.Insts.CoreOpsFunctionFnMutTupleShared1CtorOptionUsize.call_mut
        order ctors = .ok (keys, order') →
      (∀ c ∈ ctors, c.d.name ∈ order.val) →
      keys.map Prod.fst = ctors ∧
        ∀ x ∈ keys, ∃ k, x.2 = some k ∧ k.val = order.val.idxOf x.1.d.name := by
  intro ctors
  induction ctors with
  | nil =>
    intro keys order' call _
    cases Result.ok_injective call
    exact ⟨rfl, by simp⟩
  | cons c cs ih =>
    intro keys order' call valid
    simp only [StdModel.mapKeys] at call
    obtain ⟨⟨i, mid⟩, key, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    unfold inductive.ordered_ctors.closure.Insts.CoreOpsFunctionFnMutTupleShared1CtorOptionUsize.call_mut at key
    obtain ⟨found, pos, key⟩ := Leap.Refinement.Fixpoint.bind_eq_ok key
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective key)
    obtain ⟨⟨rest, last⟩, hrest, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    obtain ⟨firsts, hk⟩ := ih rest last hrest (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [firsts], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have h := ctor_position_index (order := alloc.vec.Vec.deref order) (c := c) pos
        (by simpa [alloc.vec.Vec.deref] using valid c List.mem_cons_self)
      simpa [alloc.vec.Vec.deref] using h
    · exact hk x hx

private theorem insertByKey_append_of_gt {α β : Type} (cmp : β → β → Result Ordering)
    (x : α × β) (xs : List (α × β))
    (h : ∀ y ∈ xs, cmp x.2 y.2 = .ok .gt) :
    StdModel.insertByKey cmp x xs = .ok (xs ++ [x]) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [StdModel.insertByKey, h y List.mem_cons_self, bind_ok,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), List.cons_append]

private theorem insertionSortByKeyGo_of_ordered {α β : Type} (cmp : β → β → Result Ordering)
    (outer inner : List (α × β))
    (ord : List.Pairwise (fun a b => cmp b.2 a.2 = .ok .gt) (outer ++ inner)) :
    StdModel.insertionSortByKeyGo cmp outer inner = .ok (outer ++ inner) := by
  induction inner generalizing outer with
  | nil => simp only [StdModel.insertionSortByKeyGo, List.append_nil]
  | cons x xs ih =>
    have ins := insertByKey_append_of_gt cmp x outer
      (fun y hy => (List.pairwise_append.mp ord).2.2 y hy x List.mem_cons_self)
    simp only [StdModel.insertionSortByKeyGo, ins, bind_ok]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (outer ++ [x]) (by simpa only [List.append_assoc, List.singleton_append] using ord)

private theorem ordered_ctors_sorted_input {inds : Slice inductive.Ind}
    {ctors ordered : alloc.vec.Vec inductive.Ctor}
    (orderMatches : inds.val.flatMap (·.ctors.val) = ctors.val.map (·.d.name))
    (distinct : (ctors.val.map (·.d.name)).Nodup)
    (call : inductive.ordered_ctors inds ctors = .ok (.Ok ordered)) :
    ordered.val = ctors.val := by
  unfold inductive.ordered_ctors at call
  obtain ⟨order, generated, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  have orderEq := (ctor_order_val generated).trans orderMatches
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases Result.ok_injective call
  · obtain ⟨b, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases b with
    | false =>
      obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
    | true =>
      simp only [↓reduceIte, lift, alloc.vec.Vec.deref_mut, bind_ok] at call
      obtain ⟨out, sort, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
      cases Result.ok_injective call
      unfold alloc.slice.Slice.sort_by_key at sort
      obtain ⟨⟨keyed, order'⟩, setKeys, sort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok sort
      obtain ⟨sorted, hsorted, sort⟩ := Leap.Refinement.Fixpoint.bind_eq_ok sort
      have ⟨items, eachKey⟩ := lowered_ctor_keys order _ _ order' setKeys
        (fun c hc => by rw [orderEq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩)
      change keyed.map Prod.fst = ctors.val at items
      have fit : List.Pairwise (fun a b : inductive.Ctor × Option Usize =>
          (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp b.2 a.2 = .ok .gt) keyed := by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj lt
        obtain ⟨ki, hki, vi⟩ := eachKey keyed[i] (List.getElem_mem hi)
        obtain ⟨kj, hkj, vj⟩ := eachKey keyed[j] (List.getElem_mem hj)
        have hkeyAt : ∀ (n : Nat) (hn : n < keyed.length),
            order.val.idxOf keyed[n].1.d.name = n := by
          intro n hn
          have hm : n < order.val.length := by rw [orderEq, List.length_map, ← items, List.length_map]; exact hn
          have atN : order.val[n] = keyed[n].1.d.name := by
            simp only [orderEq, ← items, List.getElem_map]
          have mem : keyed[n].1.d.name ∈ order.val := atN ▸ List.getElem_mem hm
          have index := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
          exact (List.Nodup.getElem_inj_iff (orderEq.symm ▸ distinct)).mp (index.trans atN.symm)
        rw [hkeyAt i hi] at vi
        rw [hkeyAt j hj] at vj
        rw [hki, hkj]
        change lift (core.cmp.impls.OrdUsize.cmp kj ki) = .ok .gt
        change lift (compare kj.val ki.val) = .ok .gt
        rw [Nat.compare_eq_gt.mpr (by omega : ki.val < kj.val)]
        rfl
      have fixed : StdModel.insertionSortByKey
          (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdUsize).cmp keyed = .ok keyed := by
        cases keyed with
        | nil => rfl
        | cons a rest => exact insertionSortByKeyGo_of_ordered _ ([a]) rest fit
      rw [fixed] at hsorted
      cases Result.ok_injective hsorted
      dsimp only at sort
      split at sort
      · cases Result.ok_injective sort
        simpa only [alloc.vec.Vec.val, Slice.from_val] using items
      · simp at sort

private theorem lowered_groups_wf {s : parse.Input} {rows : U32 → Option env.Decl} {np : U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (phys : RepPhysFailed s rows)
    (lowered : List.Forall₂ (LoweredFormer s np (source.map (·.signature.name))) source groups) :
    BlockInputsWF s (groups.map Prod.fst) (groups.flatMap Prod.snd) ∧
      ∀ c ∈ groups.flatMap Prod.snd, c.d.identity = none := by
  have memberNames : ∀ n ∈ source.map (·.signature.name), n.val < arenaLen s.env.names := by
    intro n hn
    obtain ⟨raw, mem, rfl⟩ := List.mem_map.mp hn
    obtain ⟨g, _, h⟩ := forall₂_mem_left' lowered mem
    obtain ⟨_, bounds, nameEq, _, _⟩ := lowered_axiom_bounds phys h.1
    exact nameEq ▸ bounds.1
  have ctorFacts (g : inductive.Ind × List inductive.Ctor) (mem : g ∈ groups) {c}
      (hc : c ∈ g.2) : CtorHandlesIn s.t c ∧ CtorNamesIn (arenaLen s.env.names) c ∧ c.d.identity = none := by
    obtain ⟨raw, hraw, h⟩ := forall₂_mem_right' lowered mem
    obtain ⟨cb, _, step⟩ := forall₂_mem_right' h.2.2.2.2.2 hc
    obtain ⟨handles, bounds, _, _, identity⟩ := lowered_axiom_bounds phys step.1
    refine ⟨handles, ⟨bounds, ?_⟩, identity⟩
    rw [step.2.1]
    exact memberNames _ (List.mem_map.mpr ⟨raw, hraw, rfl⟩)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ind mem
    obtain ⟨g, gmem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨raw, _, lower⟩ := forall₂_mem_right' lowered gmem
    obtain ⟨handles, bounds, _, _, _⟩ := lowered_axiom_bounds phys lower.1
    refine ⟨handles, bounds, ?_, ?_⟩
    · intro nm hnm
      rw [lower.2.2.2.2.1] at hnm
      obtain ⟨cb, hcb, rfl⟩ := List.mem_map.mp hnm
      have hzip : ∃ pos, (cb, pos) ∈ raw.constructors.val.zipIdx := by
        have hmem : cb ∈ (raw.constructors.val.zipIdx).map Prod.fst := by simpa using hcb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
        exact ⟨p.2, by simpa using hp⟩
      obtain ⟨pos, hpos⟩ := hzip
      obtain ⟨c, _, step⟩ := forall₂_mem_left' lower.2.2.2.2.2 hpos
      obtain ⟨_, cNames, nameEq, _, _⟩ := lowered_axiom_bounds phys step.1
      exact nameEq ▸ cNames.1
    · rw [lower.2.2.2.1]; exact memberNames
  · intro c hc
    obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
    exact ⟨(ctorFacts g hg hc).1, (ctorFacts g hg hc).2.1⟩
  · intro c hc
    obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
    exact (ctorFacts g hg hc).2.2

private theorem lowered_parent {s : parse.Input} {np : U32} {names : List U32}
    {source : List declaration.Inductive} {groups : List (inductive.Ind × List inductive.Ctor)}
    (lowered : List.Forall₂ (LoweredFormer s np names) source groups) :
    ∀ g ∈ groups, ∀ c ∈ g.2, c.induct = g.1.d.name := by
  intro g hg c hc
  obtain ⟨raw, _, lower⟩ := forall₂_mem_right' lowered hg
  obtain ⟨_, _, step⟩ := forall₂_mem_right' lower.2.2.2.2.2 hc
  exact step.2.1.trans (into_decl_ok lower.1).1.symm

private theorem filter_lowered_group
    (groups : List (inductive.Ind × List inductive.Ctor))
    (distinct : (groups.map (fun g => g.1.d.name)).Nodup)
    (parent : ∀ g ∈ groups, ∀ c ∈ g.2, c.induct = g.1.d.name)
    (g : inductive.Ind × List inductive.Ctor) (mem : g ∈ groups) :
    (groups.flatMap Prod.snd).filter (fun c => c.induct == g.1.d.name) = g.2 := by
  induction groups with
  | nil => cases mem
  | cons first tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | inTail
    · have hself : g.2.filter (fun c => c.induct == g.1.d.name) = g.2 := by
        apply List.filter_eq_self.mpr
        intro c hc
        simp [parent g List.mem_cons_self c hc]
      have hothers : (tail.flatMap Prod.snd).filter (fun c => c.induct == g.1.d.name) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        obtain ⟨other, ho, hm⟩ := List.mem_flatMap.mp hc
        have hne : other.1.d.name ≠ g.1.d.name := fun eq =>
          distinct.1 (List.mem_map.mpr ⟨other, ho, eq⟩)
        simp [parent other (List.mem_cons_of_mem _ ho) c hm, hne]
      simp only [List.flatMap_cons, List.filter_append, hself, hothers, List.append_nil]
    · have hne : first.1.d.name ≠ g.1.d.name := fun eq =>
        distinct.1 (List.mem_map.mpr ⟨g, inTail, eq.symm⟩)
      have hfirst : first.2.filter (fun c => c.induct == g.1.d.name) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c hc
        simp [parent first List.mem_cons_self c hc, hne]
      have rest := ih distinct.2 (fun other ho => parent other (List.mem_cons_of_mem _ ho)) inTail
      simp only [List.flatMap_cons, List.filter_append, hfirst, List.nil_append, rest]

private theorem lowered_ctors_denote {s after : parse.Input} {rows : U32 → Option env.Decl}
    {np nm : U32} (phys : RepPhysFailed s rows) (grow : ArenasExtend s after) :
    ∀ (raw : List declaration.Constructor) (ctors : List inductive.Ctor) (offset : Nat),
      List.Forall₂ (LoweredCtor s np nm) (raw.zipIdx offset) ctors →
      ∃ models,
        List.Forall₂ (DenotesCtorDecl s) raw models ∧
        List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
          DenotesSig after p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
          p.1.induct = nm ∧ p.1.index.val = p.2 ∧ p.1.params.val = np.val ∧
          p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
          (ctors.zipIdx offset) models := by
  intro raw
  induction raw with
  | nil =>
    intro ctors offset lower
    cases lower
    exact ⟨[], .nil, .nil⟩
  | cons src srcs ih =>
    intro ctors offset lower
    rw [List.zipIdx_cons] at lower
    cases lower with
    | @cons _ ctor _ rest step tail =>
      obtain ⟨sig, rawDen, den, nodup, _, safe, part, _⟩ := into_decl_denotes phys step.1
      obtain ⟨models, rawModels, ctorModels⟩ := ih rest (offset + 1) tail
      refine ⟨⟨sig, src.fields.val, src.unsafe_⟩ :: models, .cons ⟨rawDen, rfl, rfl⟩ rawModels, ?_⟩
      rw [List.zipIdx_cons]
      exact .cons ⟨den.mono grow, nodup, part, step.2.1, step.2.2.1, step.2.2.2.1,
        step.2.2.2.2, safe⟩ ctorModels

private theorem lowered_formers_denote {s after : parse.Input} {rows : U32 → Option env.Decl}
    {np : U32} {names : List U32}
    (phys : RepPhysFailed s rows) (grow : ArenasExtend s after)
    (ctors : List inductive.Ctor) :
    ∀ (source : List declaration.Inductive) (groups : List (inductive.Ind × List inductive.Ctor)),
      List.Forall₂ (LoweredFormer s np names) source groups →
      (∀ g ∈ groups, (ctors.filter (fun c => c.induct == g.1.d.name)) = g.2) →
      ∃ models,
        List.Forall₂ (DenotesIndDecl s) source models ∧
        List.Forall₂ (fun (ind : inductive.Ind) (t : Model.IndDecl) =>
          DenotesSig after ind.d t.sig ∧ ind.d.params.val.Nodup ∧ ind.d.«partial» = false ∧
          ind.all.val = names ∧ ind.ctors.val = (ctors.filter (fun c => c.induct == ind.d.name)).map (·.d.name) ∧
          ind.params.val = np.val ∧ ind.indices.val = t.indices ∧ ind.d.unsafe_ = t.unsafeFlag ∧
          List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
            DenotesSig after p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
            p.1.induct = ind.d.name ∧ p.1.index.val = p.2 ∧ p.1.params.val = np.val ∧
            p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
            ((ctors.filter (fun c => c.induct == ind.d.name)).zipIdx) t.ctors)
          (groups.map Prod.fst) models := by
  intro source groups lower
  induction lower with
  | nil => intro _; exact ⟨[], .nil, .nil⟩
  | @cons raw g src gs h tail ih =>
    intro filtering
    obtain ⟨sig, rawDen, den, nodup, _, safe, part, _⟩ := into_decl_denotes phys h.1
    have nameEq := (into_decl_ok h.1).1
    obtain ⟨ctorsModel, rawCtors, ctorDen⟩ := lowered_ctors_denote phys grow _ _ 0 h.2.2.2.2.2
    have ctorNames := lowered_group_ctor_names
      (List.Forall₂.cons h (List.Forall₂.nil : List.Forall₂ (LoweredFormer s np names) ([]) ([])))
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ctorNames
    have same := filtering g List.mem_cons_self
    obtain ⟨rest, rawRest, denRest⟩ := ih (fun other ho => filtering other (List.mem_cons_of_mem _ ho))
    refine ⟨⟨sig, raw.indices.val, ctorsModel, raw.unsafe_⟩ :: rest,
      .cons ⟨rawDen, rfl, rawCtors, rfl⟩ rawRest, .cons ?_ denRest⟩
    refine ⟨den.mono grow, nodup, part, h.2.2.2.1, ?_, h.2.1, h.2.2.1, safe, ?_⟩
    · rw [same]; exact ctorNames
    · rw [same, nameEq]; exact ctorDen
/-- m3-inductive §1.1 and §2.2 S0 input lowering: `add_typed`'s loop validates every former and constructor
signature by `into_decl`, `block_header` allocates the shared universe parameters, and `ordered_ctors` orders the
constructors. Either the call is refused with the failed core, or it reaches `check_block` on lowered inputs that
are well formed, whose constructors carry no identity (`into_decl`), with `Rep` kept across the level allocation;
on acceptance the lowered inputs denote the submitted block (S0 `reserve_names` makes the former names distinct, so
the lowering order matches the submitted lists). -/
theorem add_typed_reply_lower {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hcall : addTypedReply reply s block = .ok (r, s')) :
    (∃ err, r = .Err err ∧ IndFailCore s k g ctr s') ∨
    ∃ (s₁ : parse.Input) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (b : Model.BlockDecl),
      ArenasExtend s s₁ ∧ Rep s₁ k g ctr ∧
      BlockInputsWF s₁ inds.val ctors.val ∧ BlockHeaderWF s₁ header ∧
      (∀ c ∈ ctors.val, c.d.identity = none) ∧
      (r = .Ok () → DenotesInductiveBlock s block b ∧ DenotesBlockInputs s₁ inds.val ctors.val header b ∧
        CtorsFamilyMajor inds.val ctors.val) ∧
      checkBlockReply reply s₁ inds ctors header .Generated = .ok (r, s') := by
  have phys := hrep.2.2.1.core
  unfold addTypedReply at hcall
  obtain ⟨i, hi, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨mapped, hmap, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨names, hnames, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨iter, hiter, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold alloc.vec.IntoIteratorVec.into_iter at hiter
  cases Result.ok_injective hiter
  have nameEq : names.val = block.types.val.map (·.signature.name) := by
    unfold core.slice.Slice.iter at hi
    cases Result.ok_injective hi
    simp only [core.iter.traits.iterator.Iterator.map.default] at hmap
    cases Result.ok_injective hmap
    have := collect_map_slice (g := fun ty : declaration.Inductive => ty.signature.name)
      (fun _ _ => ⟨(), rfl⟩) hnames
    simpa [sliceRest, alloc.vec.Vec.deref] using this
  rcases add_typed_reply_rows reply s block.params names _ _ _ r s' hcall with
    ⟨err, returned, rfl⟩ | ⟨groups, inds, ctors, hdr, after, lower, hinds, hctors, header, run⟩
  · exact .inl ⟨err, returned, IndFailCore.of_rep_extend (ArenasExtend.refl _) hrep⟩
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.nil_append] at hinds hctors
  change inds.val = groups.map Prod.fst at hinds
  change ctors.val = groups.flatMap Prod.snd at hctors
  rw [nameEq] at lower
  obtain ⟨hwf, identities⟩ := lowered_groups_wf phys lower
  rw [← hinds, ← hctors] at hwf
  obtain ⟨headerNames, first, hfirst, hnParams, hparams, levels, hafter⟩ := block_header_ok header
  have firstAt : inds.val[0]? = some first := by simpa [alloc.vec.Vec.deref] using hfirst
  have firstMem := List.mem_of_getElem? firstAt
  have paramsBound : ∀ p ∈ (alloc.vec.Vec.deref hdr.ps).val, p.val < arenaLen s.env.names := by
    simpa [hparams, alloc.vec.Vec.deref] using (hwf.1 first firstMem).2.1.2.1
  obtain ⟨phys', grow⟩ := param_levels_phys phys paramsBound levels
  have repAfter : Rep after k g ctr :=
    hafter.symm ▸ (rep_after_term_builder phys' grow).2 hrep
  have extend : ArenasExtend s after := hafter.symm ▸ grow
  rcases run with ⟨err, returned, rfl⟩ | ⟨ordered, sorted, run⟩
  · exact .inl ⟨err, returned, IndFailCore.of_rep_extend extend repAfter⟩
  have henv := congrArg parse.Input.env hafter
  have htermGrow : ∀ d, DeclHandlesIn s.t d → DeclHandlesIn after.t d := by
    intro d bounds
    have bounds' : EnvHandlesIn s.t (fun _ => some d) :=
      fun _ raw present => Option.some.inj present ▸ bounds
    exact envHandlesIn_mono_terms phys.terms.store.terms.store phys'.terms.store.terms.store
      phys.terms.levels.mem phys'.terms.levels.mem bounds' extend.1 d.name d rfl
  have perm := (ordered_ctors_ok sorted).1
  have wfAfter : BlockInputsWF after inds.val ordered.val := by
    refine ⟨fun ind hm => ?_, fun c hm => ?_⟩
    · obtain ⟨h, n⟩ := hwf.1 ind hm
      exact ⟨htermGrow _ h, by simpa only [henv] using n⟩
    · obtain ⟨h, n⟩ := hwf.2 c (perm.subset hm)
      exact ⟨htermGrow _ h, by simpa only [henv] using n⟩
  have levelCells := (terms_param_levels_cells levels phys.terms.levels).flip
  have hdNames : hdr.names.val = inds.val.map (·.d.name) := by
    simpa [alloc.vec.Vec.deref] using headerNames
  have hdrWF : BlockHeaderWF after hdr := by
    refine ⟨?_, ?_, ?_⟩
    · intro nm mem
      rw [hdNames] at mem
      obtain ⟨ind, hmem, rfl⟩ := List.mem_map.mp mem
      exact (wfAfter.1 ind hmem).2.1.1
    · intro p hp
      rw [henv]
      exact paramsBound p (by simpa [alloc.vec.Vec.deref] using hp)
    · intro l hl
      obtain ⟨p, _, cell⟩ := forall₂_mem_right' levelCells hl
      exact phys'.terms.levels.mem.some_lt cell
  have ctorIdentity : ∀ c ∈ ordered.val, c.d.identity = none := by
    intro c hc
    exact identities c (by rw [← hctors]; exact perm.subset hc)
  rcases lowered_block_reservation (IndFailCore.of_rep_extend extend repAfter) run with
    refuse | distinct
  · exact .inl refuse
  have ndInd : (inds.val.map (·.d.name)).Nodup := by
    unfold blockNames at distinct
    exact (List.nodup_append.mp (List.nodup_append.mp distinct).1).1
  have ndCtor : (ctors.val.map (·.d.name)).Nodup := by
    unfold blockNames at distinct
    exact (perm.map _).nodup_iff.mp (List.nodup_append.mp (List.nodup_append.mp distinct).1).2.1
  have orderMatches : (alloc.vec.Vec.deref inds).val.flatMap (·.ctors.val) =
      ctors.val.map (·.d.name) := by
    rw [vec_deref_val, hinds, List.flatMap_map, hctors]
    exact lowered_group_ctor_names lower
  have sortedEq := ordered_ctors_sorted_input orderMatches ndCtor sorted
  have grouped : ordered.val = groups.flatMap Prod.snd := sortedEq.trans hctors
  have filterGroup : ∀ g ∈ groups, (ordered.val.filter (fun c => c.induct == g.1.d.name)) = g.2 := by
    rw [grouped]
    exact filter_lowered_group groups (by rwa [hinds, List.map_map] at ndInd) (lowered_parent lower)
  have familyMajor : CtorsFamilyMajor inds.val ordered.val := by
    unfold CtorsFamilyMajor
    rw [hinds, List.flatMap_map]
    refine grouped.trans ?_
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    exact List.map_congr_left fun grp mem => (filterGroup grp mem).symm
  cases r with
  | Err err =>
    exact .inr ⟨after, inds, ordered, hdr, ⟨0, []⟩, extend, repAfter, wfAfter, hdrWF,
      ctorIdentity, (fun impossible => by cases impossible), run⟩
  | Ok u =>
    cases u
    obtain ⟨models, sourceDeno, inputsDeno⟩ :=
      lowered_formers_denote phys extend ordered.val _ _ lower filterGroup
    obtain ⟨g₀, hg₀, gFirst⟩ := List.mem_map.mp (show first ∈ groups.map Prod.fst from hinds ▸ firstMem)
    obtain ⟨raw, _, lowerFirst⟩ := forall₂_mem_right' lower hg₀
    have npEq : hdr.np.val = block.params.val := by
      rw [hnParams, ← gFirst]
      exact lowerFirst.2.1
    have namesEq : hdr.names.val = block.types.val.map (·.signature.name) := by
      rw [hdNames, hinds, List.map_map]
      exact lowered_group_names lower
    refine .inr ⟨after, inds, ordered, hdr, ⟨block.params.val, models⟩, extend, repAfter, wfAfter,
      hdrWF, ctorIdentity, fun _ => ⟨⟨rfl, sourceDeno⟩, ?_, familyMajor⟩, run⟩
    refine ⟨?_, npEq, hdNames, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro empty; simp [empty] at firstAt
    · rw [hparams, ← gFirst]
      exact (into_decl_ok lowerFirst.1).2.2.2.2.2.2.2.2.1
    · intro i₀ rest he
      simp only [he, List.getElem?_cons_zero, Option.some.injEq] at firstAt
      rw [firstAt, hparams]
    · simpa only [vec_deref_val] using levelCells
    · intro c hc
      rw [grouped] at hc
      obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
      rw [lowered_parent lower g hg c hc, hdNames, hinds]
      exact List.mem_map.mpr ⟨g.1, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩
    · have hlen := congrArg List.length orderMatches
      rw [List.length_flatMap, List.length_map, vec_deref_val] at hlen
      rw [sortedEq]
      exact hlen.symm
    · simpa only [← namesEq, ← hinds] using inputsDeno

/-- m3-inductive §2.1–2.5 (stages S0–S7 / N1–N6 of §2.2 under the intra-call invariant of §2.4): an accepted run
on a safe block gives the installed rows `rs`, the entry spellings `sp` fixed at S0 (resolved before any row of the
block, with the reverse coverage `add_typed_refs_in_cone` needs), the witness `syn` of §2.1 with `BlockLayoutPos`,
freshness and reserved-name admissibility, the `BlockEv` fields at every host of a reference-closed cone (§2.5), the
cone property of the installed rows (§2.9, from the run's own footprint), arena growth and `Rep` of the state
extended by the checked entry. -/
theorem check_block_reply_safe_run {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ (rs : List Model.Row) (sp : List Model.Name) (syn : Model.BlockSyn b) (g' : RepGhost),
      sp ⊆ Model.spelledNames ∧
      (∀ nm, nm ∈ Model.spelledNames → (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp) ∧
      Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
      (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
      Model.BlockLayoutPos (Model.logical k.entries) b syn rs ∧
      (Model.RowRefsClosed (Model.cone sp k.entries (.inductive b.params b.types) rs) →
        ∀ (P : Model.Pred) (ν : Model.Renaming),
        Model.Hosts P ν (Model.cone sp k.entries (.inductive b.params b.types) rs) → Model.RecStable ν rs →
        (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) →
        Nonempty (Model.BlockEv P (b.rename ν)
          ((syn.keep fun n => (Model.coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨(.inductive b.params b.types), rs, true, sp⟩] } g' ctr :=
  check_block_reply_safe_assembly hrep hinv hwf hhdr hden hidC hord hsafe hreply hrun

/-- m3-inductive §2.5 with m1c (`BlockRows`, `BlockCheckEv`, `blockLayoutPos_hosts`): freshness, reserved-name
admissibility and the layout of a safe block give `RowsOf`; the layout carried to each host and the `BlockEv` there
give `Checks`. -/
theorem safe_block_rows_checks {k : Model.K} {b : Model.BlockDecl} {syn : Model.BlockSyn b}
    {rs : List Model.Row} {sp : List Model.Name}
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hfresh : Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs)
    (hres : ∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r)
    (hpos : Model.BlockLayoutPos (Model.logical k.entries) b syn rs)
    (hev : (Model.RowRefsClosed (Model.cone sp k.entries (.inductive b.params b.types) rs) →
        ∀ (P : Model.Pred) (ν : Model.Renaming),
        Model.Hosts P ν (Model.cone sp k.entries (.inductive b.params b.types) rs) → Model.RecStable ν rs →
        (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) →
        Nonempty (Model.BlockEv P (b.rename ν)
          ((syn.keep fun n => (Model.coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν)))) :
    Model.RowsOf k.entries (.inductive b.params b.types) rs ∧ Model.Checks sp k.entries (.inductive b.params b.types) rs := by
  have hnotUnsafe : b.isUnsafe = false :=
    List.any_eq_false.mpr fun t ht hunsafe => by
      have h := List.all_eq_true.mp hsafe t ht
      simp [hunsafe] at h
  constructor
  · change Model.BlockRows (Model.logical k.entries) (Model.flaggedNames k.entries) b rs
    exact ⟨hfresh, hres, by
      rw [hnotUnsafe]
      exact ⟨syn, hpos⟩⟩
  · intro hclosed P ν hhost hstable
    change Nonempty (Model.BlockCheckEv P (b.rename ν) (rs.map (·.rename ν)))
    refine ⟨fun _ hnames => ?_⟩
    let ev := Classical.choice (hev hclosed P ν hhost hstable
      (fun r hr => hnames _ (List.mem_map_of_mem hr)))
    exact ⟨_, ⟨Model.blockLayoutPos_hosts (sp := sp) hpos P ν hhost hstable⟩, ev⟩

/-- m3-inductive §2.6: an accepted `check_block` on a safe block (every former and constructor safe) runs the
stages S0–S7 (flat route) or S0, S1, N1–N6, S7 (nested route) of §2.2 under the intra-call invariant of §2.4, and
the witness of §2.1 gives `BlockRows` and `BlockCheckEv`: the installed rows `rs` satisfy `RowsOf`, `Checks` at a
spelled list, and `RefsInCone` (§2.9), and `Rep` holds of the extended model state. -/
theorem check_block_reply_safe_ok {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  obtain ⟨rs, sp, syn, g', hsp, -, hfresh, hres, hpos, hev, hcone, hext, hrep'⟩ :=
    check_block_reply_safe_run hrep hinv hwf hhdr hden hidC hord hsafe hreply hrun
  obtain ⟨hrows, hchecks⟩ := safe_block_rows_checks hsafe hfresh hres hpos hev
  exact ⟨rs, sp, g', hsp, hrows, hchecks, hcone, hext, hrep'⟩

/-- Body-level §1 ↔ §2 contract on acceptance (both `Arc::get_mut` branches of `save_decls`):
`addTypedReply` validates all type and constructor handles via `into_decl`, installs `rs`,
establishes `DenotesInductiveBlock`, `RowsOf`, `Checks` at `sp ⊆ spelledNames`, and `RefsInCone` on
safe blocks, preserves `ArenasExtend`, and restores `Rep` for `k` extended by the checked inductive
entry. Proof route: `Check.inductive_declare_entry_sound` (`Check/InductiveDeclareEntry`), with
`Check.check_block_nested_ok` (`Check/CheckBlockNested`) and `Check.check_container_levels_cert`
(`Check/NestedSetSupported`) for nested blocks. -/
theorem inductive_add_typed_body_ok {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : addTypedReply reply s block = .ok (.Ok (), s')) :
    ∃ b sp rs g',
      DenotesInductiveBlock s block b ∧
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  rcases add_typed_reply_lower hrep hrun with ⟨err, h, -⟩ | ⟨s₁, inds, ctors, header, b, hext, hrep₁, hwf, hhdr,
      hidC, hdens, hcb⟩
  · cases h
  · obtain ⟨hdenB, hden, hord⟩ := hdens rfl
    cases hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag))
    · obtain ⟨rs, sp, g', hsp, hrows, hchecks, hext', hrep'⟩ :=
        inductive_unsafe_block_body_sim hrep₁ hinv hwf hhdr hden hidC hsafe hreply hcb
      exact ⟨b, sp, rs, g', hdenB, hsp, hrows, hchecks, (fun h => by rw [hsafe] at h; cases h), hext.trans hext', hrep'⟩
    · obtain ⟨rs, sp, g', hsp, hrows, hchecks, hcone, hext', hrep'⟩ :=
        check_block_reply_safe_ok hrep₁ hinv hwf hhdr hden hidC hord hsafe hreply hcb
      exact ⟨b, sp, rs, g', hdenB, hsp, hrows, hchecks, fun _ => hcone, hext.trans hext', hrep'⟩

/-- Body-level §1 ↔ §2 contract on refusal (both `Arc::get_mut` branches of `save_decls`): every
error exit from `addTypedReply` (including unknown handles refused inside `into_decl`) preserves
`IndFailCore`. -/
theorem inductive_add_typed_body_err {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : addTypedReply reply s block = .ok (.Err err, s')) :
    IndFailCore s k g ctr s' := by
  rcases add_typed_reply_lower hrep hrun with ⟨err', -, hcore⟩ | ⟨s₁, inds, ctors, header, b, hext, hrep₁, hwf, hhdr,
      -, -, hcb⟩
  · exact hcore
  · exact (inductive_check_block_body_frame hext hrep₁ hwf hhdr hreply hcb).2

/-- Source-level corollary of `inductive_add_typed_body_ok` at `deviceReply`. -/
theorem inductive_add_typed_ok {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hrun : inductive.add_typed s block = .ok (.Ok (), s')) :
    ∃ b sp rs g',
      DenotesInductiveBlock s block b ∧
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr :=
  inductive_add_typed_body_ok hrep hinv deviceReply_arcReplyOK
    (by rw [inductive_add_typed_eq_deviceReply]; exact hrun)

/-- Source-level corollary of `inductive_add_typed_body_err` at `deviceReply`. -/
theorem inductive_add_typed_err {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hrun : inductive.add_typed s block = .ok (.Err err, s')) :
    IndFailCore s k g ctr s' :=
  inductive_add_typed_body_err hrep hinv deviceReply_arcReplyOK
    (by rw [inductive_add_typed_eq_deviceReply]; exact hrun)

/-- Verbatim body-level extraction of `declaration.Input.declare_inner` (`Funs.lean:86417-86492`)
with only `inductive.add_typed` replaced by `addTypedReply reply`. -/
def declareInnerReply (reply : env.Environment → DeclMapReply)
    (self : parse.Input) (declaration1 : declaration.Declaration) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← declaration.identical.Input.identical_redeclaration self declaration1
  match r with
  | core.result.Result.Ok val =>
    if val
    then Result.ok (core.result.Result.Ok (), self)
    else
      match declaration1 with
      | declaration.Declaration.Axiom signature unsafe_ =>
        let r1 ←
          declaration.Signature.into_decl signature self env.Kind.Axiom unsafe_
            false
        match r1 with
        | core.result.Result.Ok val1 =>
          parse.Input.declaration self val1 none false
        | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
      | declaration.Declaration.Definition signature value hints safety =>
        let r1 ← declaration.Input.valid_expr self value
        match r1 with
        | core.result.Result.Ok _ =>
          let b ←
            match safety with
            | declaration.Safety.Unsafe => Result.ok true
            | _ => Result.ok false
          let b1 ←
            match safety with
            | declaration.Safety.Partial => Result.ok true
            | _ => Result.ok false
          let r2 ←
            declaration.Signature.into_decl signature self (env.Kind.Definition
              value hints) b b1
          match r2 with
          | core.result.Result.Ok val1 =>
            parse.Input.declaration self val1 (some value) false
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
        | core.result.Result.Err _ => Result.ok (r1, self)
      | declaration.Declaration.Theorem signature value =>
        let r1 ← declaration.Input.valid_expr self value
        match r1 with
        | core.result.Result.Ok _ =>
          let r2 ←
            declaration.Signature.into_decl signature self env.Kind.Opaque
              false false
          match r2 with
          | core.result.Result.Ok val1 =>
            parse.Input.typed_theorem self val1 value
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
        | core.result.Result.Err _ => Result.ok (r1, self)
      | declaration.Declaration.Opaque signature value unsafe_ =>
        let r1 ← declaration.Input.valid_expr self value
        match r1 with
        | core.result.Result.Ok _ =>
          let r2 ←
            declaration.Signature.into_decl signature self env.Kind.Opaque
              unsafe_ false
          match r2 with
          | core.result.Result.Ok val1 =>
            parse.Input.declaration self val1 (some value) false
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
        | core.result.Result.Err _ => Result.ok (r1, self)
      | declaration.Declaration.Inductive block =>
        let (result, self1) ← addTypedReply reply self block
        parse.Input.finish_package self1 result
      | declaration.Declaration.Quotient signature kind =>
        let kind1 ← declaration.QuotientKind.as_str kind
        let s ←
          core.convert.IntoFrom.into
            alloc.string.String.Insts.CoreConvertFromShared0Str kind1
        let r1 ←
          declaration.Signature.into_decl signature self (env.Kind.Quot s)
            false false
        match r1 with
        | core.result.Result.Ok val1 =>
          let (result, self1) ← quotient.declare self val1 kind1
          parse.Input.finish_package self1 result
        | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
      | declaration.Declaration.MutualDefinitions defs safety =>
        declaration.Input.mutual_definition_block self defs safety
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)

/-- Verbatim body-level extraction of `declaration.Input.declare.closure_1::call_once`
(`Funs.lean:86527-86546`) with only `declaration.Input.declare_inner` replaced by
`declareInnerReply reply`. -/
def declareClosure1Reply (reply : env.Environment → DeclMapReply)
    (c : declaration.Input.declare.closure_1) (_ : Unit) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      declaration.Input.declare.closure_1) := do
  let (b, v, i, d) := c
  if b
  then let (r, i1) ← declareInnerReply reply i d
       Result.ok (r, (b, v, i1, d))
  else
    let s : _root_.Sum (core.result.Result Unit (error_ast.Error
      error.Diagnostic)) Unit ←
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
        v i 0#usize
    match s with
    | Sum.inl r => Result.ok (r, c)
    | Sum.inr _ =>
      let (r, i1) ← declareInnerReply reply i d
      Result.ok (r, (b, v, i1, d))

/-- Verbatim body-level extraction of
`core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1` (`Funs.lean:86553-86572`)
with only `call_once` replaced by `declareClosure1Reply reply`. -/
def declareAndThenReply (reply : env.Environment → DeclMapReply)
    (self : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (op : declaration.Input.declare.closure_1) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      declaration.Input.declare.closure_1) := do
  let (b, v, i, d) := op
  let (r, b1, back) ←
    match self with
    | core.result.Result.Ok _ =>
      do
      let (r1, c) ← declareClosure1Reply reply op ()
      Result.ok (r1, false, let (_, _, i1, _) := c
                     i1)
    | core.result.Result.Err _ => Result.ok (self, true, i)
  if b1
  then Result.ok (r, (b, v, back, d))
  else Result.ok (r, (b, v, back, d))

/-- Verbatim body-level extraction of `declaration.Input.declare` (`Funs.lean:106945-107001`) with
only `and_thenTupleErrorDiagnosticTupledeclareclosure_1` replaced by `declareAndThenReply reply`. -/
def declareReply (reply : env.Environment → DeclMapReply)
    (self : parse.Input) (declaration1 : declaration.Declaration) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← parse.transaction.Input.transaction_ready self
  match r with
  | core.result.Result.Ok _ =>
    let (names, types) ← declaration.Declaration.names declaration1
    let s := alloc.vec.Vec.deref names
    let i ← core.slice.Slice.iter s
    let (b, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool
        i self.env
    let b1 ← parse.Input.is_root self
    let s1 ←
      if b1
      then
        do
        let s2 := alloc.vec.Vec.deref names
        let r1 ← declaration.Input.root_declaration self s2 (¬ b)
        match r1 with
        | core.result.Result.Ok _ => Result.ok (Sum.inl ())
        | core.result.Result.Err _ => Result.ok (Sum.inr (r1, self))
      else Result.ok (Sum.inl ())
    match s1 with
    | Sum.inl _ =>
      let s2 := alloc.vec.Vec.deref names
      let r1 ← parse.views.Input.screen_copy_names self s2
      let (result, c) ←
        declareAndThenReply reply r1 (¬ b, names, self, declaration1)
      let b2 ← core.result.Result.is_ok result
      if b2
      then
        if ¬ b
        then
          let (_, _, self1, _) := c
          let b3 ← parse.views.Input.in_module self1
          if b3
          then
            let s3 := alloc.vec.Vec.deref names
            let s4 := alloc.vec.Vec.deref types
            let self2 ← parse.views.Input.register_installed self1 s3 s4
            parse.transaction.Input.transaction_result self2 result
          else parse.transaction.Input.transaction_result self1 result
        else
          let (_, _, self1, _) := c
          parse.transaction.Input.transaction_result self1 result
      else
        let (_, _, self1, _) := c
        parse.transaction.Input.transaction_result self1 result
    | Sum.inr p => Result.ok p
  | core.result.Result.Err _ => Result.ok (r, self)

/-- Extraction pins for `declareInnerReply`, `declareClosure1Reply`, `declareAndThenReply`, and
`declareReply` at `deviceReply`. -/
theorem declare_inner_eq_deviceReply (s : parse.Input) (d : declaration.Declaration) :
    declareInnerReply deviceReply s d = declaration.Input.declare_inner s d := by
  sorry

theorem declare_closure1_eq_deviceReply (c : declaration.Input.declare.closure_1) :
    declareClosure1Reply deviceReply c () =
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
        c () := by
  sorry

theorem declare_and_then_eq_deviceReply
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (op : declaration.Input.declare.closure_1) :
    declareAndThenReply deviceReply r op =
      core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 r op := by
  sorry

theorem declare_eq_deviceReply (s : parse.Input) (d : declaration.Declaration) :
    declareReply deviceReply s d = declaration.Input.declare s d := by
  sorry

/-- Body-level immediate flagged single-row or mutual-definition declaration (`Axiom true`,
`Definition .unsafe/.partial`, `Opaque true`, `MutualDefinitions`): installed directly with
`checked = true` and `Checks` trivial (`Model.Step.declareNow`). Under `Rep`, `ViewsIdle.root`
gives `s.root = false`, so `root_declaration` is dead and every refusal goes through
`transaction_result` (`RepFailed`). -/
theorem declare_flagged_body_sim {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {d : Model.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesDeclaration s raw d)
    (hflag : Model.Immediate d ∧ (∀ np ts, d ≠ .inductive np ts) ∧ (∀ sig qk, d ≠ .quotient sig qk))
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      Model.Step k (.declare d) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-! ### `declare` entry, top down (`stateful-layer-m3-inductive.md` §1.1–1.2, paper-repin `d201d182c2`) -/

/-- m3-inductive §1.2 steps 1–5: under `Rep`, `transaction_ready` passes without mutating the input, the
name reads and the freshness scan are pure, `is_root` and `in_module` are false (`ViewsIdle`), and the run is
the copy-name screen, the inner declaration and `transaction_result`. -/
theorem declare_reply_entry {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ (names : alloc.vec.Vec U32) (fresh : Bool)
      (r1 result : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (c : declaration.Input.declare.closure_1),
      parse.views.Input.screen_copy_names s (alloc.vec.Vec.deref names) = .ok r1 ∧
      declareAndThenReply reply r1 (fresh, names, s, raw) = .ok (result, c) ∧
      (parse.views.Input.in_module c.2.2.1 = .ok false →
        parse.transaction.Input.transaction_result c.2.2.1 result = .ok (r, s')) := by
  have live : parse.transaction.Input.transaction_ready s = .ok (.Ok ()) := by
    simp [parse.transaction.Input.transaction_ready, hrep.1]
  have noRoot : parse.Input.is_root s = .ok false :=
    congrArg Result.ok hrep.2.2.2.2.1.views.root
  unfold declareReply at hcall
  rw [live, bind_ok] at hcall
  obtain ⟨⟨names, types⟩, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨iterator, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨taken, _⟩, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  simp only [noRoot, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨screened, screen, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨result, c⟩, dispatched, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  refine ⟨names, _, screened, result, c, screen, dispatched, ?_⟩
  intro noModule
  rcases c with ⟨flag, returnedNames, state, declaration⟩
  change parse.views.Input.in_module state = Result.ok false at noModule
  change
    (do
      let success ← core.result.Result.is_ok result
      if success then
        if ¬ taken then
          let inModule ← parse.views.Input.in_module state
          if inModule then
            let registered ← parse.views.Input.register_installed state (alloc.vec.Vec.deref names)
              (alloc.vec.Vec.deref types)
            parse.transaction.Input.transaction_result registered result
          else parse.transaction.Input.transaction_result state result
        else parse.transaction.Input.transaction_result state result
      else parse.transaction.Input.transaction_result state result) = Result.ok (r, s') at hcall
  cases result <;> simpa [core.result.Result.is_ok, bind_ok, noModule] using hcall

/-- m3-inductive §1.2 step 3 after the inner run: an input that is represented, or that satisfies the failed core,
has idle views (`RepMarks.views`), so it is not in a module and `register_installed` is bypassed. -/
theorem in_module_false {s₀ s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : (∃ k' g', Rep s₁ k' g' ctr) ∨ IndFailCore s₀ k g ctr s₁) :
    parse.views.Input.in_module s₁ = .ok false := by
  have idle : s₁.views.current = none := by
    rcases h with ⟨_, _, rep⟩ | core
    · exact rep.2.2.2.2.1.views.current
    · obtain ⟨_, _, _, _, _, marks, _⟩ := core
      exact marks.views.current
  simp [parse.views.Input.in_module, idle, core.option.Option.is_some]

/-- m3-inductive §1.2 steps 4–6: after the copy-name screen, either the call is refused with the input
unchanged (the screen or the dependency-visibility check fails), or the run is `declare_inner`. -/
theorem declare_and_then_reply_cases {reply : env.Environment → DeclMapReply}
    {s : parse.Input} {raw : declaration.Declaration} {fresh : Bool} {names : alloc.vec.Vec U32}
    {r1 result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {c : declaration.Input.declare.closure_1}
    (hcall : declareAndThenReply reply r1 (fresh, names, s, raw) = .ok (result, c)) :
    (∃ err, result = .Err err ∧ c.2.2.1 = s) ∨ declareInnerReply reply s raw = .ok (result, c.2.2.1) := by
  unfold declareAndThenReply at hcall
  obtain ⟨⟨value, early, state⟩, chosen, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  let output : core.result.Result Unit (error_ast.Error error.Diagnostic) × declaration.Input.declare.closure_1 :=
    (value, fresh, names, state, raw)
  have returned : Result.ok output = Result.ok (result, c) := by
    simp only [uncurry_apply_pair, ite_self] at hcall
    exact hcall
  have resultEq := Prod.mk.inj (Result.ok_injective returned)
  have stateEq : c.2.2.1 = state :=
    congrArg (fun output : declaration.Input.declare.closure_1 => output.2.2.1) resultEq.2.symm
  rw [← resultEq.1, stateEq]
  cases r1 with
  | Err err =>
    cases Result.ok_injective chosen
    exact .inl ⟨err, rfl, rfl⟩
  | Ok u =>
    obtain ⟨⟨answer, innerState⟩, run, chosen⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chosen
    have answerEq : answer = value := congrArg Prod.fst (Result.ok_injective chosen)
    have inputEq : innerState.2.2.1 = state :=
      congrArg (fun output : _ × Bool × parse.Input => output.2.2) (Result.ok_injective chosen)
    rw [← answerEq, ← inputEq]
    rcases innerState with ⟨returnedFresh, returnedNames, input, returnedDecl⟩
    unfold declareClosure1Reply at run
    by_cases hFresh : fresh = true
    · simp only [hFresh] at run
      obtain ⟨⟨answer, input⟩, inner, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
      cases Result.ok_injective run
      exact .inr inner
    · simp only [hFresh] at run
      obtain ⟨vis, tested, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
      cases vis with
      | inl refusal =>
        obtain ⟨err, rfl⟩ := Session.declare_visibility_loop_err names s 0#usize refusal tested
        cases Result.ok_injective run
        exact .inl ⟨err, rfl, rfl⟩
      | inr _ =>
        obtain ⟨⟨answer, input⟩, inner, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
        cases Result.ok_injective run
        exact .inr inner

/-- m3-inductive §1.2 step 4: an input that has not been mutated satisfies the failed core. -/
theorem IndFailCore.of_rep {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) : IndFailCore s k g ctr s := by
  exact IndFailCore.of_rep_extend (ArenasExtend.refl s) hrep

/-- m3-inductive §1.1 (`IndFailCore`): `transaction_result` on a refusal sets `transaction_failed`, which turns
the failed core into `RepFailed` of the poisoned model state. -/
theorem repFailed_of_indFailCore {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : IndFailCore s₀ k g ctr s) :
    ∃ g', RepFailed { s with transaction_failed := true } { k with failed := true } g' ctr := by
  obtain ⟨_, _, rows, phys, forward, marks, caches⟩ := h
  refine ⟨{ g with rows }, rfl, rfl, ?_, ?_, ?_, ⟨caches.baseHolder, caches.constant⟩⟩
  · cases phys
    constructor <;> assumption
  · intro row member
    obtain ⟨n, raw, present, denotes⟩ := forward row member
    have extend : ArenasExtend s { s with transaction_failed := true } := ArenasExtend.refl s
    exact ⟨n, raw, present, denotes.mono extend⟩
  · refine { marks with views := marks.views.congr rfl rfl, model := ?_ }
    cases marks.model
    constructor <;> assumption

/-- `ArenasExtend` is transitive: each of its prefix and cell-extension clauses is. -/
theorem ArenasExtend.trans {s₀ s₁ s₂ : parse.Input} (h₁ : ArenasExtend s₀ s₁) (h₂ : ArenasExtend s₁ s₂) :
    ArenasExtend s₀ s₂ :=
  Layered.Sim.ArenasExtend.trans h₁ h₂

/-- `ArenasExtend` reads only the arenas, which setting `transaction_failed` leaves alone. -/
theorem ArenasExtend.failOn {s s' : parse.Input} (h : ArenasExtend s s') :
    ArenasExtend s { s' with transaction_failed := true } := by
  exact h

/-- m3-inductive §1.2 step 7 for the installed kinds (m1a §6.2–6.3): `install` installs the denoted row, checked
now (`Immediate`) or deferred, or is refused with the failed core. -/
theorem declare_install_sim {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool} {d : Model.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d) (hfp : fp = true → isThm = true)
    (hnotInd : ∀ np ts, d ≠ .inductive np ts)
    (hcall : parse.Input.install s rawRow val isThm fp = .ok (r, s₁)) :
    ArenasExtend s s₁ ∧
    (r = .Ok () → ∃ k' g', Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s₁) := by
  have hnf : k.failed = false := hrep.2.1
  by_cases himm : Model.Immediate d
  · obtain ⟨hext, hok, herr⟩ := install_immediate_sim hrep hinv hden hfp himm hcall
    refine ⟨hext, fun hr => ?_, herr⟩
    obtain ⟨sp, rs, g', hsp, hrows, hchecks, hrep'⟩ := hok hr
    exact ⟨_, g', .declareNow hnf himm hsp hrows hchecks (fun np ts h => absurd h (hnotInd np ts)), hrep'⟩
  · obtain ⟨hext, hok, herr⟩ := install_deferred_sim hrep hinv hden hfp himm hcall
    refine ⟨hext, fun hr => ?_, herr⟩
    obtain ⟨sp, rs, g', hsp, hrows, hrep'⟩ := hok hr
    exact ⟨_, g', .declareDeferred hnf himm hsp hrows, hrep'⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: an axiom is validated by `into_decl` and installed by `install` (`declare_install_sim`, with `into_decl_denotes`). -/
theorem declare_axiom_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {u : Bool}
    (hid : declaration.identical.Input.identical_redeclaration s (.Axiom sig u) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Axiom sig u) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Axiom sig u) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases signatureResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok row =>
    obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
      into_decl_denotes hrep.2.2.1.core intoDecl
    let d := Model.Decl.axiom signature u
    have denotes : DenotesInstallInput s row none false d := ⟨rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
    obtain ⟨extension, accepted, refused⟩ := declare_install_sim (fp := false) hrep hinv denotes
      (fun impossible => by cases impossible) (by intro _ _ impossible; simp [d] at impossible) hcall
    refine ⟨extension, fun success => ?_, refused⟩
    obtain ⟨k', g', step, rep⟩ := accepted success
    exact ⟨d, k', g', ⟨rawSig, rfl⟩, (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: a definition's value is validated (`valid_expr_denotes`), its signature by `into_decl`, and the row is installed (`declare_install_sim`). -/
theorem declare_definition_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {v : U32} {h : env.Hints} {sf : declaration.Safety}
    (hid : declaration.identical.Input.identical_redeclaration s (.Definition sig v h sf) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Definition sig v h sf) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Definition sig v h sf) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨valueResult, validValue, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases valueResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok checked =>
    cases checked
    have dispatch :
        (∃ err, result = .Err err ∧ s₁ = s) ∨
          ∃ row, sig.into_decl s (.Definition v h) (safetyOfRaw sf == .unsafe) (safetyOfRaw sf == .partial) =
            Result.ok (.Ok row) ∧ parse.Input.install s row (some v) false false = Result.ok (result, s₁) := by
      cases sf <;> simp only [bind_ok] at hcall
      all_goals
        obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        cases signatureResult with
        | Err err =>
          cases Result.ok_injective hcall
          exact .inl ⟨err, rfl, rfl⟩
        | Ok row =>
          refine .inr ⟨row, ?_, hcall⟩
          simpa only [
            show (safetyOfRaw .Safe == .unsafe) = false by decide,
            show (safetyOfRaw .Safe == .partial) = false by decide,
            show (safetyOfRaw .Unsafe == .unsafe) = true by decide,
            show (safetyOfRaw .Unsafe == .partial) = false by decide,
            show (safetyOfRaw .Partial == .unsafe) = false by decide,
            show (safetyOfRaw .Partial == .partial) = true by decide] using intoDecl
    rcases dispatch with ⟨err, rfl, rfl⟩ | ⟨row, intoDecl, installed⟩
    · exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
    · obtain ⟨body, bodyRead⟩ := valid_expr_denotes hrep.2.2.1.core validValue
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes hrep.2.2.1.core intoDecl
      let d := Model.Decl.definition signature body (hintsOfRaw h) (safetyOfRaw sf)
      have denotes : DenotesInstallInput s row (some v) false d :=
        ⟨v, h, rowSig, nodup, bodyRead, rfl, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
      obtain ⟨extension, accepted, refused⟩ := declare_install_sim hrep hinv denotes
        (fun impossible => by cases impossible) (by intro _ _ impossible; simp [d] at impossible) installed
      refine ⟨extension, fun success => ?_, refused⟩
      obtain ⟨k', g', step, rep⟩ := accepted success
      exact ⟨d, k', g', ⟨rawSig, bodyRead, rfl, rfl⟩,
        (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: a theorem's value is validated, its signature by `into_decl`, and `typed_theorem` installs it deferred (`declare_install_sim`). -/
theorem declare_theorem_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {v : U32}
    (hid : declaration.identical.Input.identical_redeclaration s (.Theorem sig v) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Theorem sig v) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Theorem sig v) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨valueResult, validValue, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases valueResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok checked =>
    cases checked
    obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases signatureResult with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
    | Ok row =>
      obtain ⟨body, bodyRead⟩ := valid_expr_denotes hrep.2.2.1.core validValue
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes hrep.2.2.1.core intoDecl
      let d := Model.Decl.theorem signature body
      have denotes : DenotesInstallInput s row (some v) true d := ⟨v, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
      obtain ⟨extension, accepted, refused⟩ := declare_install_sim (fp := true) hrep hinv denotes
        (fun _ => rfl) (by intro _ _ impossible; simp [d] at impossible) hcall
      refine ⟨extension, fun success => ?_, refused⟩
      obtain ⟨k', g', step, rep⟩ := accepted success
      exact ⟨d, k', g', ⟨rawSig, bodyRead⟩, (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: an opaque's value is validated, its signature by `into_decl`, and the row is installed (`declare_install_sim`). -/
theorem declare_opaque_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {v : U32} {u : Bool}
    (hid : declaration.identical.Input.identical_redeclaration s (.Opaque sig v u) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Opaque sig v u) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Opaque sig v u) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨valueResult, validValue, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases valueResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok checked =>
    cases checked
    obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases signatureResult with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
    | Ok row =>
      obtain ⟨body, bodyRead⟩ := valid_expr_denotes hrep.2.2.1.core validValue
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes hrep.2.2.1.core intoDecl
      let d := Model.Decl.opaque signature body u
      have denotes : DenotesInstallInput s row (some v) false d := ⟨v, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
      obtain ⟨extension, accepted, refused⟩ := declare_install_sim (fp := false) hrep hinv denotes
        (fun impossible => by cases impossible) (by intro _ _ impossible; simp [d] at impossible) hcall
      refine ⟨extension, fun success => ?_, refused⟩
      obtain ⟨k', g', step, rep⟩ := accepted success
      exact ⟨d, k', g', ⟨rawSig, bodyRead, rfl⟩, (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.4, m3-inductive §1.2 step 7: a quotient's signature is validated by `into_decl`, `quotient::declare` installs it (`quotient_declare_sim`, which needs `hstdQuot`), and `finish_package` closes the package (`finish_package_frame`). -/
theorem declare_quotient_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    {sig : declaration.Signature} {qk : declaration.QuotientKind}
    (hid : declaration.identical.Input.identical_redeclaration s (.Quotient sig qk) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Quotient sig qk) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Quotient sig qk) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨encoded, hencoded, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨tag, htag, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨signature, hsignature, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases signature with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun h => by cases h), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok rawRow =>
    let kind := quotKindOfRaw qk
    let text : String := match kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
    have hencodedText : encoded = toStr text := by
      cases qk <;> exact (Result.ok_injective hencoded).symm
    have hfits : text.toByteArray.size ≤ U32.max := by
      apply lit_fits
      cases qk <;> dsimp [text, kind, quotKindOfRaw] <;> decide +kernel
    have htagText : tag = text := stringOfStr_toStr hfits (by
      change StdModel.stringOfStr encoded = .ok tag at htag
      rwa [hencodedText] at htag)
    have hascii : ∀ c ∈ text.toList, c.toNat < 128 := by
      have all : (text.toList.all fun c => decide (c.toNat < 128)) = true := by
        cases qk <;> dsimp [text, kind, quotKindOfRaw] <;> decide +kernel
      simpa only [List.all_eq_true, decide_eq_true_eq] using all
    have htext : strToUTF8? encoded = some text := by
      rw [hencodedText]
      apply strToUTF8_of_bytes
      unfold bv
      rw [toStr_ascii hfits hascii, sbv_ascii hascii]
    obtain ⟨modelSig, hden, hsig, hn, hkind, hu, hp, hidentity⟩ :=
      into_decl_denotes hrep.2.2.1.core hsignature
    obtain ⟨⟨res, mid⟩, hquot, hfin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨hext, hok, herr⟩ :=
      quotient_declare_sim hrep hinv hstdQuot hsig hn (hkind.trans (congrArg env.Kind.Quot htagText))
        ⟨hu, hp⟩ (by cases qk <;> exact htext) hidentity hquot
    cases res with
    | Ok u =>
      cases u
      change parse.Input.finish_package mid (.Ok ()) = Result.ok (result, s₁) at hfin
      obtain ⟨hname, sp, rs, g', hsp, hrows, hchecks, hrep'⟩ := hok rfl
      obtain ⟨rfl, hcount, -, -, -, -, -, -, hRep⟩ :=
        finish_package_frame (s₀ := s)
          (k := { k with entries := k.entries ++ [⟨.quotient modelSig kind, rs, true, sp⟩] })
          (g := g') (ctr := ctr) hfin
      refine ⟨by rw [hcount rfl]; exact hext, fun _ => ?_, fun _ h => by cases h⟩
      exact ⟨.quotient modelSig kind, _, g', ⟨hden, rfl⟩,
        (fun _ _ h => by cases h; exact hname),
        .declareNow hrep.2.1 trivial hsp hrows hchecks (fun _ _ h => by cases h), hRep hrep'⟩
    | Err err =>
      change parse.Input.finish_package mid (.Err err) = Result.ok (result, s₁) at hfin
      obtain ⟨rfl, -, -, -, -, -, -, hIF, -⟩ :=
        finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) hfin
      have fail := hIF (herr err rfl)
      exact ⟨fail.2.1, (fun h => by cases h), fun _ _ => fail⟩

/-- m1a §6.3, m3-inductive §1.2 step 7: a mutual definition block is installed by `mutual_definition_block` (`mutual_definition_block_sim`). -/
theorem declare_mutual_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {defs : alloc.vec.Vec declaration.MutualDefinition} {sf : declaration.Safety}
    (hid : declaration.identical.Input.identical_redeclaration s (.MutualDefinitions defs sf) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.MutualDefinitions defs sf) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.MutualDefinitions defs sf) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨hext, hok, herr⟩ := mutual_definition_block_sim hrep hinv rfl hcall
  refine ⟨hext, fun hr => ?_, herr⟩
  obtain ⟨members, sp, rs, g', hden, hsp, hrows, hchecks, hrep'⟩ := hok hr
  exact ⟨.mutualDefs members (safetyOfRaw sf), _, g', ⟨hden, rfl⟩,
    (fun sig qk h => by cases h),
    .declareNow hrep.2.1 trivial hsp hrows hchecks (fun np ts h => by cases h), hrep'⟩

/-- m3-inductive §1.1–1.2 step 7: an inductive block is checked and installed by `add_typed` (the §1 ↔ §2
contract `inductive_add_typed_body_ok` / `inductive_add_typed_body_err`) and closed by `finish_package`
(`finish_package_frame`). -/
theorem declare_inductive_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev)) {block : declaration.InductiveBlock}
    (hid : declaration.identical.Input.identical_redeclaration s (.Inductive block) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Inductive block) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Inductive block) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨⟨res, s₂⟩, hadd, hfin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases res with
  | Ok u =>
    change parse.Input.finish_package s₂ (.Ok u) = Result.ok (result, s₁) at hfin
    obtain ⟨b, sp, rs, g', hden, hsp, hrows, hchecks, hcone, hext, hrep'⟩ :=
      inductive_add_typed_body_ok hrep hinv hreply hadd
    obtain ⟨rfl, hok, -, -, -, -, -, -, hRep⟩ :=
      finish_package_frame (s₀ := s) (k := { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] })
        (g := g') (ctr := ctr) hfin
    refine ⟨by rw [hok rfl]; exact hext, fun _ => ⟨.inductive b.params b.types, _, g', hden,
      (fun sig qk h => by cases h), .declareNow hrep.2.1 trivial hsp hrows hchecks
        (fun np ts h hsafe => by cases h; exact hcone hsafe), hRep hrep'⟩, (fun err h => by cases h)⟩
  | Err e =>
    change parse.Input.finish_package s₂ (.Err e) = Result.ok (result, s₁) at hfin
    have hcore := inductive_add_typed_body_err hrep hinv hreply hadd
    obtain ⟨rfl, -, herr, -, -, -, -, hIF, -⟩ := finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) hfin
    have hcore' := hIF hcore
    exact ⟨hcore'.2.1, (fun h => by cases h), fun _ _ => hcore'⟩

/-- m3-inductive §1.2 step 7 with m1a §6.2–6.4 per kind: after `identical_redeclaration` returned `Ok(false)`,
`declare_inner` dispatches on the declaration's kind and either installs the rows of the denoted declaration or is
refused with the failed core. -/
theorem declare_inner_fresh_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hcall : declareInnerReply reply s raw = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  cases raw with
  | Axiom sig u => exact declare_axiom_arm_sim hrep hinv hid hcall
  | Definition sig v h sf => exact declare_definition_arm_sim hrep hinv hid hcall
  | Theorem sig v => exact declare_theorem_arm_sim hrep hinv hid hcall
  | Opaque sig v u => exact declare_opaque_arm_sim hrep hinv hid hcall
  | Inductive block => exact declare_inductive_arm_sim hrep hinv hreply hid hcall
  | Quotient sig qk => exact declare_quotient_arm_sim hrep hinv hstdQuot hid hcall
  | MutualDefinitions defs sf => exact declare_mutual_arm_sim hrep hinv hid hcall

/-- m3-inductive §1.3, m1a §6.4: an identical redeclaration of a quotient repeats an earlier quotient row; by
`Inv.rows` that row belongs to an earlier quotient entry, whose name is canonical by the trace invariant. -/
theorem identical_quotient_name {k : Model.K} {sig : Model.Signature} {qk : Model.QuotKind} (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hid : Model.Identical k.entries (.quotient sig qk)) : sig.name = Model.quotName qk := by
  obtain ⟨_, row, _, found, signature, ⟨family, eqName, kind⟩, _, _⟩ := hid
  obtain ⟨entry, present, member⟩ :=
    List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  have layout := hinv.rows i entry atEntry
  generalize decl : entry.decl = d at layout
  cases d with
  | quotient ownSig ownKind =>
    have nameCanonical := hstdQuot entry present ownSig ownKind decl
    obtain ⟨fam, mk, eq, _, _, _, _, _, _, _, _, _, _, rowEq⟩ := layout
    rw [rowEq] at member
    have same := List.mem_singleton.mp member
    subst row
    obtain rfl : ownKind = qk := (Model.Kind.quotient.inj kind).1
    exact signature.1.trans nameCanonical
  | «inductive» np types =>
    exact absurd kind (Model.BlockRows.not_quotient layout row member qk family eqName)
  | mutualDefs defs safety =>
    obtain ⟨_, _, _, _, rowEq⟩ := layout
    rw [rowEq] at member
    obtain ⟨defn, _, rfl⟩ := List.mem_map.mp member
    cases kind
  | «axiom» _ unsafe_ | «opaque» _ _ unsafe_ =>
    cases unsafe_ <;>
      first
      | obtain ⟨_, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
      | obtain ⟨_, _, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
  | definition _ _ _ safety =>
    cases safety <;>
      first
      | obtain ⟨_, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
      | obtain ⟨_, _, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
  | «theorem» =>
    obtain ⟨_, _, _, rowEq⟩ := layout
    rw [rowEq] at member
    have same := List.mem_singleton.mp member
    subst row
    cases kind

/-- m3-inductive §1.2 steps 6–7 and the per-kind simulations: `declare_inner` either returns on an identical
redeclaration, or installs the rows of the denoted declaration and restores `Rep`, or is refused with
`IndFailCore` (before `transaction_result` sets `transaction_failed`). -/
theorem declare_inner_reply_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareInnerReply reply s raw = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  have hcall' := hcall
  unfold declareInnerReply at hcall'
  obtain ⟨rid, hid, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall'
  cases rid with
  | Ok b =>
    cases b with
    | true =>
      simp only [↓reduceIte] at hrest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
      obtain ⟨d, hden, hident⟩ := identical_redeclaration_sound hrep hid
      exact ⟨ArenasExtend.refl s, fun _ => ⟨d, k, g, hden, fun sig qk hd => identical_quotient_name hinv hstdQuot (hd ▸ hident),
        .declareIdentical hrep.2.1 hident, hrep⟩, (fun err h => by cases h)⟩
    | false => exact declare_inner_fresh_sim hrep hinv hstdQuot hreply hid hcall
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
    exact ⟨ArenasExtend.refl s, (fun h => by cases h), fun _ _ => IndFailCore.of_rep hrep⟩

/-- Body-level uniform 3.4 simulation theorem for `declareReply` across all 7 declaration kinds
(covering both `Arc::get_mut` branches of `save_decls`). Under `Rep`, `ViewsIdle.root` ensures
`s.root = false`, so `root_declaration` never returns early and every error passes through
`transaction_result`, establishing `RepFailed`. `hstdQuot` carries the trace invariant
`StandardQuots` across the identical-redeclaration path. -/
theorem declare_body_sim {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
          Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.Step k (.declare d) .err k') ∧
        k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  obtain ⟨names, fresh, r1, result, c, -, hthen, htr'⟩ := declare_reply_entry hrep hcall
  have finish : ((∃ k' g', Rep c.2.2.1 k' g' ctr) ∨ IndFailCore s k g ctr c.2.2.1) →
      r = result ∧ s' = Session.failOn result c.2.2.1 :=
    fun h => Session.transaction_result_eq (htr' (in_module_false h))
  have refused : ∀ (s₁ : parse.Input) (err : error_ast.Error error.Diagnostic), ArenasExtend s s₁ →
      IndFailCore s k g ctr s₁ →
      ∃ k' g', ArenasExtend s (Session.failOn (.Err err) s₁) ∧
        ((.Err err : core.result.Result Unit (error_ast.Error error.Diagnostic)) = .Ok () →
          ∃ d, DenotesDeclaration s raw d ∧ (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
            Model.Step k (.declare d) .ok k' ∧ Rep (Session.failOn (.Err err) s₁) k' g' ctr) ∧
        (∀ err', (.Err err : core.result.Result Unit (error_ast.Error error.Diagnostic)) = .Err err' →
          (∃ d, Model.Step k (.declare d) .err k') ∧
          k' = { k with failed := true } ∧ RepFailed (Session.failOn (.Err err) s₁) k' g' ctr) := by
    intro s₁ err hext hcore
    obtain ⟨g', hfail⟩ := repFailed_of_indFailCore hcore
    exact ⟨{ k with failed := true }, g', ArenasExtend.failOn hext, (fun h => by cases h),
      fun _ _ => ⟨⟨Model.Decl.inductive 0 List.nil, .declareRefused⟩, rfl, hfail⟩⟩
  rcases declare_and_then_reply_cases hthen with ⟨err, rfl, hs⟩ | hinner
  · obtain ⟨rfl, rfl⟩ := finish (.inl ⟨k, g, hs ▸ hrep⟩)
    rw [hs]
    exact refused s err (ArenasExtend.refl s) (IndFailCore.of_rep hrep)
  · obtain ⟨hext, hok, herr⟩ := declare_inner_reply_sim hrep hinv hstdQuot hreply hinner
    cases result with
    | Ok u =>
      obtain ⟨d, k', g', hden, hq, hstep, hrep'⟩ := hok rfl
      obtain ⟨rfl, rfl⟩ := finish (.inl ⟨k', g', hrep'⟩)
      exact ⟨k', g', hext, fun _ => ⟨d, hden, hq, hstep, hrep'⟩, (fun err h => by cases h)⟩
    | Err err =>
      obtain ⟨rfl, rfl⟩ := finish (.inr (herr err rfl))
      exact refused _ err hext (herr err rfl)

/-- Source-level corollary of `declare_flagged_body_sim` at `deviceReply`. -/
theorem declare_flagged_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {d : Model.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesDeclaration s raw d)
    (hflag : Model.Immediate d ∧ (∀ np ts, d ≠ .inductive np ts) ∧ (∀ sig qk, d ≠ .quotient sig qk))
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      Model.Step k (.declare d) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) :=
  declare_flagged_body_sim hrep hinv hden hflag deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

/-- Source-level corollary of `declare_body_sim` at `deviceReply`. -/
theorem declare_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
          Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.Step k (.declare d) .err k') ∧
        k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) :=
  declare_body_sim hrep hinv hstdQuot deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

end Layered.Stateful
