module

public import SessionTheory.Inductive.DiscoverAt

@[expose] public section

/-!
# The session instance of discovery

At structural-name heads a decoded tree is a raw tree. The tree operations of discovery commute with
that correspondence, so a run of discovery over decoded trees at structural names, with the `_aux_k`
spellings as private families, is a run of the signed raw discovery.
-/

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

set_option autoImplicit false

/-- A decoded tree with structural-name heads as a raw tree. -/
def DExpr.toRaw : DExpr Lean.Name → RawExpr
  | .bound i => .bound i
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (toRaw f) (toRaw a)
  | .lam t b => .lam (toRaw t) (toRaw b)
  | .pi t b => .pi (toRaw t) (toRaw b)
  | .letE t v b => .letE (toRaw t) (toRaw v) (toRaw b)
  | .proj o i s => .proj o i (toRaw s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

namespace DExpr

theorem ofRaw_toRaw : ∀ d : DExpr Lean.Name, ofRaw d.toRaw = d
  | .bound _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => by simp only [toRaw, ofRaw, ofRaw_toRaw f, ofRaw_toRaw a]
  | .lam t b => by simp only [toRaw, ofRaw, ofRaw_toRaw t, ofRaw_toRaw b]
  | .pi t b => by simp only [toRaw, ofRaw, ofRaw_toRaw t, ofRaw_toRaw b]
  | .letE t v b => by simp only [toRaw, ofRaw, ofRaw_toRaw t, ofRaw_toRaw v, ofRaw_toRaw b]
  | .proj o i s => by simp only [toRaw, ofRaw, ofRaw_toRaw s]

theorem toRaw_injective {d d' : DExpr Lean.Name} (h : d.toRaw = d'.toRaw) : d = d' := by
  rw [← ofRaw_toRaw d, ← ofRaw_toRaw d', h]

theorem map_toRaw_injective {ds ds' : List (DExpr Lean.Name)} (h : ds.map toRaw = ds'.map toRaw) : ds = ds' :=
  List.map_injective_iff.mpr (fun _ _ => toRaw_injective) h

theorem spine_toRaw : ∀ d : DExpr Lean.Name, rawExprSpine d.toRaw = (d.spine.1.toRaw, d.spine.2.map toRaw)
  | .app f a => by
    simp only [toRaw, rawExprSpine, spine, spine_toRaw f, List.map_append, List.map_cons, List.map_nil]
  | .bound _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ _ _ => rfl

theorem peelPis_toRaw : ∀ (k : Nat) (d : DExpr Lean.Name), peelRawPis k d.toRaw = (peelPis k d).map toRaw
  | 0, _ => rfl
  | k + 1, .pi _ b => by simp only [toRaw, peelRawPis, peelPis, peelPis_toRaw k b]
  | _ + 1, .bound _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .app _ _ | _ + 1, .lam _ _
  | _ + 1, .letE _ _ _ | _ + 1, .proj _ _ _ | _ + 1, .natLit _ | _ + 1, .strLit _ => rfl

theorem mentions_toRaw (targets : List Lean.Name) :
    ∀ d : DExpr Lean.Name, rawExprMentions targets d.toRaw = true ↔ d.Mentions (· ∈ targets)
  | .bound _ | .sort _ | .natLit _ | .strLit _ => by simp [toRaw, rawExprMentions, Mentions]
  | .const n _ => by simp [toRaw, rawExprMentions, Mentions]
  | .app f a => by simp [toRaw, rawExprMentions, Mentions, mentions_toRaw targets f, mentions_toRaw targets a]
  | .lam t b => by simp [toRaw, rawExprMentions, Mentions, mentions_toRaw targets t, mentions_toRaw targets b]
  | .pi t b => by simp [toRaw, rawExprMentions, Mentions, mentions_toRaw targets t, mentions_toRaw targets b]
  | .letE t v b => by
    simp [toRaw, rawExprMentions, Mentions, mentions_toRaw targets t, mentions_toRaw targets v,
      mentions_toRaw targets b, or_assoc]
  | .proj o _ s => by simp [toRaw, rawExprMentions, Mentions, mentions_toRaw targets s]

theorem abstractParam_toRaw (np cb : Nat) :
    ∀ (ib : Nat) (d : DExpr Lean.Name),
      abstractRawParam np cb ib d.toRaw = (abstractParam np cb ib d).map toRaw
  | ib, .bound idx => by
    simp only [toRaw, abstractRawParam, abstractParam]
    split_ifs <;> rfl
  | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => rfl
  | ib, .app f a => by
    simp only [toRaw, abstractRawParam, abstractParam, abstractParam_toRaw np cb ib f,
      abstractParam_toRaw np cb ib a]
    cases abstractParam np cb ib f <;> cases abstractParam np cb ib a <;> rfl
  | ib, .lam t b => by
    simp only [toRaw, abstractRawParam, abstractParam, abstractParam_toRaw np cb ib t,
      abstractParam_toRaw np cb (ib + 1) b]
    cases abstractParam np cb ib t <;> cases abstractParam np cb (ib + 1) b <;> rfl
  | ib, .pi t b => by
    simp only [toRaw, abstractRawParam, abstractParam, abstractParam_toRaw np cb ib t,
      abstractParam_toRaw np cb (ib + 1) b]
    cases abstractParam np cb ib t <;> cases abstractParam np cb (ib + 1) b <;> rfl
  | ib, .letE t v b => by
    simp only [toRaw, abstractRawParam, abstractParam, abstractParam_toRaw np cb ib t,
      abstractParam_toRaw np cb ib v, abstractParam_toRaw np cb (ib + 1) b]
    cases abstractParam np cb ib t <;> cases abstractParam np cb ib v <;>
      cases abstractParam np cb (ib + 1) b <;> rfl
  | ib, .proj o i s => by
    simp only [toRaw, abstractRawParam, abstractParam, abstractParam_toRaw np cb ib s]
    cases abstractParam np cb ib s <;> rfl

theorem lift_toRaw (amount : Nat) :
    ∀ (cutoff : Nat) (d : DExpr Lean.Name), rawExprLift amount cutoff d.toRaw = (lift amount cutoff d).toRaw
  | c, .bound i => by by_cases h : i < c <;> simp [toRaw, rawExprLift, lift, h]
  | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => rfl
  | c, .app f a => by simp only [toRaw, rawExprLift, lift, lift_toRaw amount c f, lift_toRaw amount c a]
  | c, .lam t b => by simp only [toRaw, rawExprLift, lift, lift_toRaw amount c t, lift_toRaw amount (c + 1) b]
  | c, .pi t b => by simp only [toRaw, rawExprLift, lift, lift_toRaw amount c t, lift_toRaw amount (c + 1) b]
  | c, .letE t v b => by
    simp only [toRaw, rawExprLift, lift, lift_toRaw amount c t, lift_toRaw amount c v, lift_toRaw amount (c + 1) b]
  | c, .proj o i s => by simp only [toRaw, rawExprLift, lift, lift_toRaw amount c s]

theorem instParams_toRaw (pNames : List Lean.Name) (ls : List RawUniv) (ds : List (DExpr Lean.Name)) :
    ∀ (depth : Nat) (d : DExpr Lean.Name),
      rawExprInstParams pNames ls (ds.map toRaw) depth d.toRaw = (instParams pNames ls ds depth d).toRaw
  | depth, .bound idx => by
    simp only [toRaw, rawExprInstParams, instParams, List.length_map]
    split_ifs with h1 h2
    · rfl
    · rw [List.getElem?_map]
      cases ds[ds.length - 1 - (idx - depth)]? with
      | none => exact lift_toRaw depth 0 (.bound idx)
      | some x => exact lift_toRaw depth 0 x
    · rfl
  | _, .sort _ | _, .natLit _ | _, .strLit _ => rfl
  | _, .const _ _ => rfl
  | depth, .app f a => by
    simp only [toRaw, rawExprInstParams, instParams, instParams_toRaw pNames ls ds depth f,
      instParams_toRaw pNames ls ds depth a]
  | depth, .lam t b => by
    simp only [toRaw, rawExprInstParams, instParams, instParams_toRaw pNames ls ds depth t,
      instParams_toRaw pNames ls ds (depth + 1) b]
  | depth, .pi t b => by
    simp only [toRaw, rawExprInstParams, instParams, instParams_toRaw pNames ls ds depth t,
      instParams_toRaw pNames ls ds (depth + 1) b]
  | depth, .letE t v b => by
    simp only [toRaw, rawExprInstParams, instParams, instParams_toRaw pNames ls ds depth t,
      instParams_toRaw pNames ls ds depth v, instParams_toRaw pNames ls ds (depth + 1) b]
  | depth, .proj o i s => by
    simp only [toRaw, rawExprInstParams, instParams, instParams_toRaw pNames ls ds depth s]

theorem mapM_abstractParam_toRaw (np cb : Nat) :
    ∀ (args : List (DExpr Lean.Name)),
      (args.map toRaw).mapM (abstractRawParam np cb 0) = (args.mapM (abstractParam np cb 0)).map (·.map toRaw)
  | List.nil => rfl
  | a :: as => by
    simp only [List.map_cons, List.mapM_cons, abstractParam_toRaw, mapM_abstractParam_toRaw np cb as]
    cases abstractParam np cb 0 a <;> cases as.mapM (abstractParam np cb 0) <;> rfl

end DExpr

/-- A container at structural-name heads as signed container metadata. -/
def ContainerAt.toSpec (ci : ContainerAt Lean.Name) : PriorContainerSpec :=
  ⟨ci.occ, ci.sortIdx, ci.nsorts, ci.nlevels, ci.nparams, ci.siblingOccs, ci.levelParams,
    ci.siblingCtors.map (·.map DExpr.toRaw)⟩

/-- A registry key at structural-name heads as a signed key. -/
def AuxKeyAt.toKey (k : AuxKeyAt Lean.Name) : AuxSpecKey :=
  ⟨k.containerOcc, k.containerSort, k.rawLevels, k.abstractedParams.map DExpr.toRaw⟩

/-- A registry entry at structural-name heads as a signed entry. -/
def AuxEntryAt.toEntry (e : AuxEntryAt Lean.Name) : DiscoverAuxEntry :=
  ⟨e.key.toKey, e.priv, e.specializedCtorBodies.map DExpr.toRaw⟩

theorem AuxKeyAt.toKey_injective {k k' : AuxKeyAt Lean.Name} (h : k.toKey = k'.toKey) : k = k' := by
  obtain ⟨a, b, c, d⟩ := k
  obtain ⟨a', b', c', d'⟩ := k'
  simp only [toKey, AuxSpecKey.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  rw [DExpr.map_toRaw_injective h]

/-- The `_aux_k` spelling of the private family of allocation ordinal `k`. -/
def auxSpelling (k : Nat) : Lean.Name := .str .anonymous s!"_aux_{k}"

section Simulation

variable {containers : Lean.Name → Option (ContainerAt Lean.Name)} {primary : List Lean.Name} {np : Nat}

/-- The signed catalogue of a catalogue at structural-name heads. -/
def toSpecs (containers : Lean.Name → Option (ContainerAt Lean.Name)) : Lean.Name → Option PriorContainerSpec :=
  fun n => (containers n).map ContainerAt.toSpec

theorem DExpr.toRaw_eq_const {d : DExpr Lean.Name} {n : Lean.Name} {us : List RawUniv}
    (h : d.toRaw = .const n us) : d = .const n us := by
  cases d <;> simp_all [DExpr.toRaw]

theorem mentions_active {reg : List (AuxEntryAt Lean.Name)} (d : DExpr Lean.Name) :
    rawExprMentions (primary ++ (reg.map AuxEntryAt.toEntry).map (·.privName)) d.toRaw = true ↔
      d.Mentions (fun x => x ∈ primary ∨ ∃ ent ∈ reg, ent.priv = x) := by
  rw [DExpr.mentions_toRaw]
  have : (fun x => x ∈ primary ++ (reg.map AuxEntryAt.toEntry).map (·.privName)) =
      (fun x => x ∈ primary ∨ ∃ ent ∈ reg, ent.priv = x) := by
    funext x; simp [AuxEntryAt.toEntry]
  rw [this]

/-- A hit at structural-name heads is a signed hit. -/
theorem containerHit_toRaw {reg : List (AuxEntryAt Lean.Name)} {e : DExpr Lean.Name} {hd ls args ci}
    (h : ContainerHit containers primary reg e hd ls args ci) :
    rawExprSpine e.toRaw = (.const hd ls, args.map DExpr.toRaw) ∧ toSpecs containers hd = some ci.toSpec ∧
      ls.length = ci.toSpec.nlevels ∧ ci.toSpec.nparams ≤ (args.map DExpr.toRaw).length ∧
      ((args.map DExpr.toRaw).take ci.toSpec.nparams).any
        (rawExprMentions (primary ++ (reg.map AuxEntryAt.toEntry).map (·.privName))) = true := by
  obtain ⟨hsp, hc, hl, hn, d, hd, hm⟩ := h
  refine ⟨by rw [DExpr.spine_toRaw, hsp]; rfl, by simp [toSpecs, hc], hl, by simpa [ContainerAt.toSpec] using hn, ?_⟩
  rw [← List.map_take, List.any_map, List.any_eq_true]
  exact ⟨d, hd, (mentions_active d).2 hm⟩

/-- A signed hit at the raw image of a tree at structural-name heads is a hit. -/
theorem containerHit_ofRaw {reg : List (AuxEntryAt Lean.Name)} {e : DExpr Lean.Name} {cName ls rargs ci}
    (h : rawExprSpine e.toRaw = (.const cName ls, rargs) ∧ toSpecs containers cName = some ci ∧
      ls.length = ci.nlevels ∧ ci.nparams ≤ rargs.length ∧
      (rargs.take ci.nparams).any (rawExprMentions (primary ++ (reg.map AuxEntryAt.toEntry).map (·.privName))) = true) :
    ∃ args ci', ContainerHit containers primary reg e cName ls args ci' := by
  obtain ⟨hsp, hc, hl, hn, hm⟩ := h
  rw [DExpr.spine_toRaw] at hsp
  simp only [Prod.mk.injEq] at hsp
  obtain ⟨hhd, hargs⟩ := hsp
  simp only [toSpecs, Option.map_eq_some_iff] at hc
  obtain ⟨ci', hc', rfl⟩ := hc
  refine ⟨e.spine.2, ci', ?_, hc', hl, by simpa [← hargs, ContainerAt.toSpec] using hn, ?_⟩
  · rw [← DExpr.toRaw_eq_const hhd]
  · rw [← hargs, ← List.map_take, List.any_map, List.any_eq_true] at hm
    obtain ⟨d, hd, hm⟩ := hm
    exact ⟨d, by simpa [ContainerAt.toSpec] using hd, (mentions_active d).1 hm⟩

/-- Discovery over decoded trees at structural-name heads, with the `_aux_k` spellings as private
families, is the signed raw discovery on the raw trees. -/
theorem DiscoverExprAt.toRaw {cb e reg q reg' q'}
    (h : DiscoverExprAt containers primary auxSpelling np cb e reg q reg' q') :
    DiscoverExprStep (toSpecs containers) primary np cb e.toRaw (reg.map AuxEntryAt.toEntry)
      (q.map (·.map DExpr.toRaw)) (reg'.map AuxEntryAt.toEntry) (q'.map (·.map DExpr.toRaw)) := by
  induction h with
  | @hitExisting cb e hd ls args ci absDs reg q hhit habs hex =>
    obtain ⟨hsp, hc, hl, hn, hm⟩ := containerHit_toRaw hhit
    refine .hitExisting (absDs := absDs.map DExpr.toRaw) hsp hc hl hn hm ?_ ?_
    · rw [← List.map_take, DExpr.mapM_abstractParam_toRaw]; simp [ContainerAt.toSpec, habs]
    · obtain ⟨ent, he, hk⟩ := hex
      exact ⟨ent.toEntry, List.mem_map_of_mem he, by simp [AuxEntryAt.toEntry, hk, AuxKeyAt.toKey, ContainerAt.toSpec]⟩
  | @hitAlloc cb e hd ls args ci absDs reg q newEntries hhit habs hnone hso hsc hne hents =>
    obtain ⟨hsp, hc, hl, hn, hm⟩ := containerHit_toRaw hhit
    have := DiscoverExprStep.hitAlloc (containers := toSpecs containers) (primaryNames := primary) (np := np)
      (cb := cb) (reg := reg.map AuxEntryAt.toEntry) (q := q.map (·.map DExpr.toRaw))
      (newEntries := newEntries.map AuxEntryAt.toEntry) (absDs := absDs.map DExpr.toRaw) hsp hc hl hn hm
      (by rw [← List.map_take, DExpr.mapM_abstractParam_toRaw]; simp [ContainerAt.toSpec, habs])
      (by
        intro ent he hk
        obtain ⟨ent', he', rfl⟩ := List.mem_map.1 he
        exact hnone ent' he' (AuxKeyAt.toKey_injective hk))
      (by simpa [ContainerAt.toSpec] using hso) (by simpa [ContainerAt.toSpec] using hsc)
      (by simpa [ContainerAt.toSpec] using hne)
      (by
        intro j
        obtain ⟨hk, hp, hf⟩ := hents j
        simp only [List.getElem_map]
        refine ⟨by simp [AuxEntryAt.toEntry, hk, AuxKeyAt.toKey, ContainerAt.toSpec], ?_, ?_⟩
        · simp [AuxEntryAt.toEntry, hp, auxSpelling]
        · simp only [ContainerAt.toSpec, AuxEntryAt.toEntry, List.getElem_map, List.forall₂_map_left_iff,
            List.forall₂_map_right_iff]
          refine hf.imp fun ctor spec ⟨peeled, hpe, hsb⟩ => ⟨peeled.toRaw, ?_, ?_⟩
          · rw [DExpr.peelPis_toRaw, hpe]; rfl
          · rw [hsb, DExpr.instParams_toRaw])
    simpa [List.map_append, Function.comp_def, AuxEntryAt.toEntry] using this
  | missApp hmiss _ _ ih1 ih2 =>
    refine .missApp ?_ ih1 ih2
    rintro ⟨cName, ls, rargs, ci, hraw⟩
    obtain ⟨args, ci', hhit⟩ := containerHit_ofRaw (e := .app _ _) hraw
    exact hmiss ⟨cName, ls, args, ci', hhit⟩
  | missPi _ _ ih1 ih2 => exact .missPi ih1 ih2
  | missLam _ _ ih1 ih2 => exact .missLam ih1 ih2
  | missLet _ _ _ ih1 ih2 ih3 => exact .missLet ih1 ih2 ih3
  | missProj _ ih => exact .missProj ih
  | @missLeaf cb e reg q hleaf =>
    refine .missLeaf ?_
    cases e <;> simp_all [DExpr.toRaw]

theorem DiscoverCtorsAt.toRaw {cs reg q reg' q'}
    (h : DiscoverCtorsAt containers primary auxSpelling np cs reg q reg' q') :
    DiscoverCtorsStep (toSpecs containers) primary np (cs.map DExpr.toRaw) (reg.map AuxEntryAt.toEntry)
      (q.map (·.map DExpr.toRaw)) (reg'.map AuxEntryAt.toEntry) (q'.map (·.map DExpr.toRaw)) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons he.toRaw ih

theorem DiscoverQueueAt.toRaw {reg q reg'}
    (h : DiscoverQueueAt containers primary auxSpelling np reg q reg') :
    DiscoverQueueRun (toSpecs containers) primary np (reg.map AuxEntryAt.toEntry)
      (q.map (·.map DExpr.toRaw)) (reg'.map AuxEntryAt.toEntry) := by
  induction h with
  | done => exact .done
  | step hc _ ih => exact .step hc.toRaw ih

end Simulation

end Leap.SessionTheory
