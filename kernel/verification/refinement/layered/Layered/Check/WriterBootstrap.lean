import Layered.Check.WriterDecodes

/-!
# Bootstrap Registry Decomposition for Row 16 (`EncodeBootstrapRegistrySpec`)

Decomposes `EncodeBootstrapRegistrySpec` (`Layered.Check.WriterDecodes`) along the layout
`encode_bootstrap_registry` (`artifact/io/bootstrap.rs:13-71`) writes: the header (magic, toolchain,
the section identities, zero padding to a 4-byte boundary), the owner table of every declaration
in name order, and per section its module name, direct dependencies and encoded tables.

- `bootLayout` is that byte layout as a pure function;
- `EncodeBootstrapLayoutSpec`: a returning `encode_bootstrap_registry` writes `bootLayout` of the
  sections' identities, of an owner list that is a permutation of every `(name, ordinal, row)`
  declaration triple of the sections sorted by name (`SortUnstableByKeyLaw`), and of the sections'
  modules;
- `decodeRegistry_bootLayout`: `decodeRegistry` reads `bootLayout` back;
- `encode_bootstrap_registry_of_parts`: the two give `EncodeBootstrapRegistrySpec`.
-/

namespace Layered.Check

open Aeneas Aeneas.Std Result Kernel Leap.Image Leap.EndStatement Leap.SessionTheory
  Leap.Refinement.Terms Leap.Refinement.Fixpoint

/-! ### 1. The byte layout -/

/-- Little-endian bytes of a `u32` value. -/
def le32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n / 65536 % 256),
    UInt8.ofNat (n / 16777216 % 256)]

/-- `Writer::count` then the entries of a `u32` table. -/
def encU32Table (xs : List Nat) : List UInt8 := le32 xs.length ++ xs.flatMap le32

/-- `Writer::blob`: a counted byte string. -/
def encBlob (bs : List UInt8) : List UInt8 := le32 bs.length ++ bs

/-- One section identity: module id, digest, provenance byte. -/
def encIdentity (i : BootIdentity) : List UInt8 := le32 i.module ++ i.digest ++ [UInt8.ofNat i.provenance]

/-- Magic, toolchain, the counted identities, and zero padding to a 4-byte boundary. -/
def bootHeader (toolchain : List UInt8) (ids : List BootIdentity) : List UInt8 :=
  let h := bootMagic ++ toolchain ++ le32 ids.length ++ ids.flatMap encIdentity
  h ++ List.replicate ((4 - h.length % 4) % 4) 0

/-- The counted owner table: `(ordinal, row)` per declaration. -/
def encOwners (owners : List (Nat × Nat)) : List UInt8 :=
  le32 owners.length ++ owners.flatMap fun p => le32 p.1 ++ le32 p.2

/-- One section's module: its name, its direct dependencies, and its encoded tables. -/
def encModule (nm : List UInt8) (direct : List Nat) (tables : List UInt8) : List UInt8 :=
  encBlob nm ++ encU32Table direct ++ tables

/-- The registry layout `encode_bootstrap_registry` writes. -/
def bootLayout (toolchain : List UInt8) (ids : List BootIdentity) (owners : List (Nat × Nat))
    (modules : List (List UInt8)) : List UInt8 :=
  bootHeader toolchain ids ++ encOwners owners ++ modules.flatten

/-! ### 2. The encoder writes the layout -/

/-- Declaration `row` of section `ordinal` has name `name` in `input`'s installed artifacts. -/
def OwnerTriple (input : parse.Input) (sections : Slice (U32 × Array U8 32#usize))
    (t : Nat × Nat × Nat) : Prop :=
  ∃ (hord : t.2.1 < sections.val.length) (inst : parse.artifact.Installed) (c : Usize) (nm : U32),
    lookupArtifactInMap input.views.artifacts (sections.val[t.2.1]'hord).1 = Result.ok (some inst) ∧
    storage.packed.MappedArtifactRows.declaration_count inst.rows = Result.ok c ∧
    t.2.2 < c.val ∧
    (∀ ix : Usize, ix.val = t.2.2 →
      storage.packed.MappedArtifactRows.declaration inst.rows ix = Result.ok (some nm)) ∧
    nm.val = t.1

/-- A returning `encode_bootstrap_registry` writes `bootLayout`: the identities and modules of the
sections in order, and the owners of a permutation of every declaration triple sorted by name. -/
def EncodeBootstrapLayoutSpec : Prop :=
  ∀ (input : parse.Input) (sections : Slice (U32 × Array U8 32#usize))
    (toolchain : Array U8 32#usize) (reg : alloc.vec.Vec U8),
    SortUnstableByKeyLaw →
    BootstrapViewsOK input sections →
    parse.artifact.io.bootstrap.encode_bootstrap_registry input sections toolchain = Result.ok (.Ok reg) →
    ∃ (ids : List BootIdentity) (triples : List (Nat × Nat × Nat)) (modules : List (List UInt8)),
      u8ListToUInt8 reg.val = bootLayout (u8ListToUInt8 toolchain.val) ids
        (triples.map fun t => (t.2.1, t.2.2)) modules ∧
      ids.length = sections.val.length ∧ modules.length = sections.val.length ∧
      (∀ t, t ∈ triples ↔ OwnerTriple input sections t) ∧ triples.Nodup ∧
      triples.Pairwise (fun a b => a.1 ≤ b.1) ∧
      ids.length < 2 ^ 32 ∧ triples.length < 2 ^ 32 ∧
      (∀ t ∈ triples, t.2.1 < 2 ^ 32 ∧ t.2.2 < 2 ^ 32) ∧
      ∀ (ord : Nat) (hord : ord < sections.val.length),
        let p := sections.val[ord]'hord
        ∃ (inst : parse.artifact.Installed) (nmStr : String) (tblBytes : Slice U8),
          lookupArtifactInMap input.views.artifacts p.1 = Result.ok (some inst) ∧
          displayView inst.«name» = some nmStr ∧
          storage.packed.MappedArtifactRows.encoded_tables inst.rows = Result.ok tblBytes ∧
          ids[ord]? = some ⟨p.1.val, u8ListToUInt8 p.2.val, provenanceByte inst.provenance⟩ ∧
          modules[ord]? = some (encModule nmStr.toUTF8.toList (inst.direct.val.map (·.val))
            (u8ListToUInt8 tblBytes.val)) ∧
          nmStr.toUTF8.toList.length < 2 ^ 32 ∧ inst.direct.val.length < 2 ^ 32


theorem encodeBootstrapLayoutSpec : EncodeBootstrapLayoutSpec := by
  sorry
/-! ### Cursor reads -/

/-- A cursor whose run on a prefix carries over to every extension of it. -/
def CursorExt {α : Type} (p : Cursor α) : Prop :=
  ∀ s r v s', p s = some (v, s') → p (s ++ r) = some (v, s' ++ r)

theorem cursor_bind_apply {α β : Type} (p : Cursor α) (f : α → Cursor β) (s : List UInt8) :
    (p >>= f) s = (p s).bind (fun x => f x.1 x.2) := by
  change (do let (a, s) ← p s; f a s) = _
  cases p s <;> rfl

theorem cursor_bind_some {α β : Type} {p : Cursor α} {f : α → Cursor β} {s s' : List UInt8} {a : α}
    (h : p s = some (a, s')) : (p >>= f) s = f a s' := by
  rw [cursor_bind_apply, h]; rfl

theorem cursorExt_bind {α β : Type} {p : Cursor α} {f : α → Cursor β} (hp : CursorExt p)
    (hf : ∀ a, CursorExt (f a)) : CursorExt (p >>= f) := by
  intro s r v s' h
  rw [cursor_bind_apply] at h
  obtain ⟨⟨a, s₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  rw [cursor_bind_some (hp s r a s₁ h₁)]
  exact hf a s₁ r v s' h

theorem cursorExt_pure {α : Type} (a : α) : CursorExt (pure a : Cursor α) := by
  intro s r v s' h
  cases h; rfl

theorem cursorExt_failure {α : Type} : CursorExt (failure : Cursor α) := by
  intro s r v s' h; cases h

theorem cursorExt_ite {α : Type} {c : Prop} [Decidable c] {p q : Cursor α} (hp : CursorExt p)
    (hq : CursorExt q) : CursorExt (if c then p else q) := by
  split
  · exact hp
  · exact hq

theorem take_apply (n : Nat) (s : List UInt8) :
    take n s = if n ≤ s.length then some (s.take n, s.drop n) else none := rfl

theorem cursorExt_take (n : Nat) : CursorExt (take n) := by
  intro s r v s' h
  rw [take_apply] at h ⊢
  split at h
  · rename_i hn
    cases h
    rw [ite_eq_left (by simp; omega), List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
  · cases h

theorem take_append (l rest : List UInt8) : take l.length (l ++ rest) = some (l, rest) := by
  rw [take_apply, ite_eq_left (by simp)]
  simp

theorem cursorExt_readU32 : CursorExt readU32 :=
  cursorExt_bind (cursorExt_take 4) fun _ => cursorExt_pure _

theorem cursorExt_readByte : CursorExt readByte := by
  unfold readByte
  refine cursorExt_bind (cursorExt_take 1) fun bs => ?_
  split
  · exact cursorExt_pure _
  · exact cursorExt_failure

theorem cursorExt_readCount (w : Nat) : CursorExt (readCount w) := by
  intro s r v s' h
  unfold readCount at h ⊢
  rw [cursor_bind_apply] at h
  obtain ⟨⟨n, s₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  rw [cursor_bind_some (cursorExt_readU32 s r n s₁ h₁)]
  have hg : ∀ t : List UInt8, (get : Cursor (List UInt8)) t = some (t, t) := fun _ => rfl
  rw [cursor_bind_some (hg s₁)] at h
  rw [cursor_bind_some (hg (s₁ ++ r))]
  split at h
  · rw [cursor_bind_apply] at h; cases h
  · rename_i hc
    cases h
    split
    · rename_i hc'
      exfalso; apply hc
      simp only [List.length_append] at hc'
      exact lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hc'
    · rfl

theorem cursorExt_mapM {α β : Type} {f : α → Cursor β} (hf : ∀ a, CursorExt (f a)) :
    ∀ l : List α, CursorExt (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact cursorExt_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact cursorExt_bind (hf a) fun _ => cursorExt_bind (cursorExt_mapM hf l) fun _ => cursorExt_pure _

theorem cursorExt_readId (bound : Nat) : CursorExt (readId bound) := by
  unfold readId
  refine cursorExt_bind cursorExt_readU32 fun id => ?_
  change CursorExt (if id ≥ bound then (failure >>= fun _ => pure id) else pure id)
  exact cursorExt_ite (cursorExt_bind cursorExt_failure fun _ => cursorExt_pure _) (cursorExt_pure _)

theorem cursorExt_readRow (nb : Nat) : CursorExt (readRow nb) := by
  unfold readRow
  exact cursorExt_bind (cursorExt_readId nb) fun _ => cursorExt_bind (cursorExt_readId nb) fun _ =>
    cursorExt_bind (cursorExt_take 32) fun _ => cursorExt_bind cursorExt_readU32 fun _ => cursorExt_pure _

theorem cursorExt_readU32Table : CursorExt readU32Table := by
  unfold readU32Table
  exact cursorExt_bind (cursorExt_readCount 4) fun n => cursorExt_mapM (fun _ => cursorExt_readU32) _

theorem cursorExt_readLevelTable : CursorExt readLevelTable := by
  unfold readLevelTable
  exact cursorExt_bind (cursorExt_readCount 5) fun n => cursorExt_mapM (fun _ =>
    cursorExt_bind cursorExt_readU32 fun _ => cursorExt_bind cursorExt_readByte fun _ => cursorExt_pure _) _

/-- The table tail of `readModule`, which `decodeArtifactTables` runs to the end of its bytes. -/
def tablesGo (nb : Nat) : Cursor (List Nat × List (Nat × Nat) × List Nat × List BootRow) := do
  let names ← readU32Table
  let levels ← readLevelTable
  let terms ← readU32Table
  let n ← readCount 44
  let rows ← (List.range n).mapM fun _ => readRow nb
  pure (names, levels, terms, rows)

theorem cursorExt_tablesGo (nb : Nat) : CursorExt (tablesGo nb) := by
  unfold tablesGo
  exact cursorExt_bind cursorExt_readU32Table fun _ => cursorExt_bind cursorExt_readLevelTable fun _ =>
    cursorExt_bind cursorExt_readU32Table fun _ => cursorExt_bind (cursorExt_readCount 44) fun n =>
      cursorExt_bind (cursorExt_mapM (fun _ => cursorExt_readRow nb) _) fun _ => cursorExt_pure _

theorem decodeArtifactTables_go {nb : Nat} {t : List UInt8}
    {X : List Nat × List (Nat × Nat) × List Nat × List BootRow} (h : decodeArtifactTables nb t = some X)
    (rest : List UInt8) : tablesGo nb (t ++ rest) = some (X, rest) := by
  have h' : (tablesGo nb t).bind (fun x => if x.2 = [] then some x.1 else none) = some X := h
  obtain ⟨⟨v, r⟩, hv, h'⟩ := Option.bind_eq_some_iff.mp h'
  simp only at h'
  split at h'
  · rename_i hr
    cases h'; subst hr
    simpa using cursorExt_tablesGo nb t rest X ([] : List UInt8) hv
  · cases h'

theorem readModule_eq (nb : Nat) : readModule nb =
    readText >>= fun nm => readU32Table >>= fun dr => tablesGo nb >>= fun tb =>
      pure (BootModule.mk nm dr tb.1 tb.2.1 tb.2.2.1 tb.2.2.2) := by
  unfold readModule tablesGo
  simp only [bind_assoc, pure_bind]

theorem le32_length (n : Nat) : (le32 n).length = 4 := rfl

theorem u32LE_le32 {n : Nat} (h : n < 2 ^ 32) : u32LE (le32 n) = n := by
  simp only [u32LE, le32, natOfBytesLE, UInt8.toNat_ofNat', Nat.reducePow]
  omega

theorem readU32_le32 {n : Nat} (h : n < 2 ^ 32) (rest : List UInt8) :
    readU32 (le32 n ++ rest) = some (n, rest) := by
  unfold readU32
  rw [cursor_bind_some (by simpa [le32_length] using take_append (le32 n) rest)]
  change some (u32LE (le32 n), rest) = _
  rw [u32LE_le32 h]

theorem readByte_cons (b : UInt8) (rest : List UInt8) : readByte (b :: rest) = some (b.toNat, rest) := by
  unfold readByte
  rw [cursor_bind_some (by simpa using take_append [b] rest)]
  rfl

theorem readCount_le32 {w n : Nat} (h : n < 2 ^ 32) {rest : List UInt8} (hn : n ≤ rest.length / w) :
    readCount w (le32 n ++ rest) = some (n, rest) := by
  unfold readCount
  rw [cursor_bind_some (readU32_le32 h rest)]
  have hg : (get : Cursor (List UInt8)) rest = some (rest, rest) := rfl
  rw [cursor_bind_some hg]
  split
  · rename_i hc; omega
  · rfl

/-- Reading `l.length` items off their concatenated encodings, one chunk each. -/
theorem mapM_read_chunks {β γ : Type} {p : Cursor γ} :
    ∀ (l : List β) (chunks : List (List UInt8)) (ys : List γ),
      l.length = chunks.length → ys.length = chunks.length →
      (∀ k (hk : k < chunks.length) (hy : k < ys.length) r, p (chunks[k] ++ r) = some (ys[k], r)) →
      ∀ rest, l.mapM (fun _ => p) (chunks.flatten ++ rest) = some (ys, rest)
  | [], [], [], _, _, _, rest => rfl
  | _ :: l, c :: cs, y :: ys, hl, hy, h, rest => by
    have h0 := h 0 (by simp) (by simp) (cs.flatten ++ rest)
    simp only [List.getElem_cons_zero] at h0
    rw [List.mapM_cons, List.flatten_cons, List.append_assoc, cursor_bind_some h0]
    rw [cursor_bind_some (mapM_read_chunks l cs ys (by simpa using hl) (by simpa using hy)
      (fun k hk hy' r => h (k + 1) (by simpa using hk) (by simpa using hy') r) rest)]
    rfl
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | _, [], _ :: _, _, hy, _, _ => by simp at hy
  | _, _ :: _, [], _, hy, _, _ => by simp at hy

theorem readU32Table_enc {xs : List Nat} (hx : ∀ x ∈ xs, x < 2 ^ 32) (hlen : xs.length < 2 ^ 32)
    (rest : List UInt8) : readU32Table (encU32Table xs ++ rest) = some (xs, rest) := by
  unfold readU32Table encU32Table
  have hfl : xs.flatMap le32 = (xs.map le32).flatten := by simp [List.flatMap]
  have hflen : (xs.flatMap le32).length = 4 * xs.length := by
    clear hx hlen hfl
    induction xs with
    | nil => rfl
    | cons y ys ih => simp only [List.flatMap_cons, List.length_append, le32_length, ih, List.length_cons]; omega
  rw [List.append_assoc, cursor_bind_some (readCount_le32 hlen (by simp [hflen]; omega))]
  rw [hfl]
  exact mapM_read_chunks _ _ _ (by simp) (by simp)
    (fun k hk hy r => by simpa using readU32_le32 (hx _ (List.getElem_mem hy)) r) rest

theorem readText_enc {n : List UInt8} {s : String} (hu : utf8 n = some s) (hn : n.length < 2 ^ 32)
    (rest : List UInt8) : readText (encBlob n ++ rest) = some (s, rest) := by
  unfold readText encBlob
  rw [List.append_assoc, cursor_bind_some (readCount_le32 hn (by simp)),
    cursor_bind_some (take_append n rest)]
  simp only [hu]
  rfl

theorem readIdentity_enc {i : BootIdentity} (hm : i.module < 2 ^ 32) (hd : i.digest.length = 32)
    (hp : i.provenance ≤ 2) (rest : List UInt8) :
    readIdentity (encIdentity i ++ rest) = some (i, rest) := by
  unfold readIdentity encIdentity
  simp only [List.append_assoc, List.singleton_append]
  rw [cursor_bind_some (readU32_le32 hm _)]
  have ht := take_append i.digest (UInt8.ofNat i.provenance :: rest)
  rw [hd] at ht
  rw [cursor_bind_some ht, cursor_bind_some (readByte_cons _ rest)]
  have hpv : (UInt8.ofNat i.provenance).toNat = i.provenance := by
    simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega
  rw [hpv]
  split
  · omega
  · rfl

theorem readPair_enc {o r : Nat} (ho : o < 2 ^ 32) (hr : r < 2 ^ 32) (rest : List UInt8) :
    (do let a ← readU32; let b ← readU32; pure (a, b) : Cursor (Nat × Nat)) (le32 o ++ le32 r ++ rest) =
      some ((o, r), rest) := by
  rw [List.append_assoc, cursor_bind_some (readU32_le32 ho _), cursor_bind_some (readU32_le32 hr _)]
  rfl

theorem readModule_enc {nb : Nat} {n t : List UInt8} {d : List Nat} {s : String}
    {X : List Nat × List (Nat × Nat) × List Nat × List BootRow}
    (hu : utf8 n = some s) (hn : n.length < 2 ^ 32) (hd : ∀ x ∈ d, x < 2 ^ 32) (hdl : d.length < 2 ^ 32)
    (ht : decodeArtifactTables nb t = some X) (rest : List UInt8) :
    readModule nb (encBlob n ++ encU32Table d ++ t ++ rest) =
      some (BootModule.mk s d X.1 X.2.1 X.2.2.1 X.2.2.2, rest) := by
  rw [readModule_eq]
  simp only [List.append_assoc]
  rw [cursor_bind_some (readText_enc hu hn _), cursor_bind_some (readU32Table_enc hd hdl _),
    cursor_bind_some (decodeArtifactTables_go ht rest)]
  rfl

theorem remaining_apply (s : List UInt8) : remaining s = some (s.length, s) := rfl

theorem flatMap_encIdentity_length {ids : List BootIdentity} (h : ∀ i ∈ ids, i.digest.length = 32) :
    (ids.flatMap encIdentity).length = 37 * ids.length := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encIdentity, le32_length,
      List.length_nil, h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    omega

theorem flatMap_pair_length (owners : List (Nat × Nat)) :
    (owners.flatMap fun p => le32 p.1 ++ le32 p.2).length = 8 * owners.length := by
  induction owners with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, le32_length, ih]
    omega

theorem take_append_of_length {l : List UInt8} {n : Nat} (h : l.length = n) (rest : List UInt8) :
    take n (l ++ rest) = some (l, rest) := by
  subst h; exact take_append l rest

theorem take_pad (a b c d rest : List UInt8) :
    take ((4 - ((a ++ (b ++ (c ++ (d ++ (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++
        rest))))).length - (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++ rest).length) % 4) % 4)
      (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++ rest) =
    some (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0, rest) := by
  have e : (a ++ (b ++ (c ++ (d ++ (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++
      rest))))).length - (List.replicate ((4 - (a ++ (b ++ (c ++ d))).length % 4) % 4) 0 ++ rest).length =
      (a ++ (b ++ (c ++ d))).length := by
    simp only [List.length_append]; omega
  rw [e]
  exact take_append_of_length (by simp) rest

/-! ### 3. The decoder reads the layout back -/

/-- `decodeRegistry` reads `bootLayout` back: a 32-byte toolchain, identities with 32-byte digests
and provenance at most 2, as many owners as declarations, and modules whose tables decode. -/
theorem decodeRegistry_bootLayout (toolchain : List UInt8) (ids : List BootIdentity)
    (owners : List (Nat × Nat)) (names : List (List UInt8)) (directs : List (List Nat))
    (tables : List (List UInt8)) (mods : List BootModule) (declCount nameBound : Nat)
    (htc : toolchain.length = 32)
    (hids : ∀ i ∈ ids, i.digest.length = 32 ∧ i.provenance ≤ 2 ∧ i.module < 2 ^ 32)
    (hown : owners.length = declCount ∧ ∀ p ∈ owners, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32)
    (hlen : names.length = ids.length ∧ directs.length = ids.length ∧ tables.length = ids.length ∧
      mods.length = ids.length)
    (hmods : ∀ k (hk : k < mods.length),
      ∃ (hn : k < names.length) (hd : k < directs.length) (ht : k < tables.length),
        utf8 (names[k]'hn) = some (mods[k]'hk).name ∧ (directs[k]'hd) = (mods[k]'hk).direct ∧
        (∀ x ∈ directs[k]'hd, x < 2 ^ 32) ∧
        decodeArtifactTables nameBound (tables[k]'ht) =
          some ((mods[k]'hk).names, (mods[k]'hk).levels, (mods[k]'hk).terms, (mods[k]'hk).rows))
    (hsmall : ids.length < 2 ^ 32 ∧ declCount < 2 ^ 32 ∧ (∀ n ∈ names, n.length < 2 ^ 32) ∧
      (∀ d ∈ directs, d.length < 2 ^ 32)) :
    decodeRegistry
        (bootLayout toolchain ids owners
          ((List.range ids.length).filterMap fun k => do
            let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
            pure (encBlob n ++ encU32Table d ++ t)))
        declCount nameBound =
      some ⟨toolchain, ids, owners, mods⟩ := by
  obtain ⟨hnl, hdl, htl, hml⟩ := hlen
  obtain ⟨hidl, hdc, hnamesS, hdirsS⟩ := hsmall
  have hfm : ((List.range ids.length).filterMap fun k => do
        let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
        pure (encBlob n ++ encU32Table d ++ t)) =
      (List.range ids.length).map fun k =>
        encBlob (names.getD k List.nil) ++ encU32Table (directs.getD k List.nil) ++ tables.getD k List.nil := by
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < names.length by omega),
      List.getElem?_eq_getElem (show k < directs.length by omega),
      List.getElem?_eq_getElem (show k < tables.length by omega)]
  have hidFM : ids.flatMap encIdentity = (ids.map encIdentity).flatten := by simp [List.flatMap]
  have hownFM : (owners.flatMap fun p => le32 p.1 ++ le32 p.2) =
      (owners.map fun p => le32 p.1 ++ le32 p.2).flatten := by simp [List.flatMap]
  have hdig : ∀ i ∈ ids, i.digest.length = 32 := fun i hi => (hids i hi).1
  have hidLen := flatMap_encIdentity_length hdig
  have hownLen := flatMap_pair_length owners
  rw [hfm]
  unfold decodeRegistry decodeRegistry.go
  simp only [bootLayout, bootHeader, encOwners, List.append_assoc, StateT.run]
  rw [cursor_bind_some (take_append bootMagic _)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [cursor_bind_some (take_append_of_length htc _)]
  rw [cursor_bind_some (readCount_le32 hidl ?h37)]
  case h37 => simp only [List.length_append, hidLen]; omega
  rw [hidFM]
  rw [cursor_bind_some (mapM_read_chunks (List.range ids.length) (ids.map encIdentity) ids (by simp) (by simp)
    (fun k hk hy r => by
      simp only [List.getElem_map]
      exact readIdentity_enc (hids _ (List.getElem_mem hy)).2.2 (hids _ (List.getElem_mem hy)).1
        (hids _ (List.getElem_mem hy)).2.1 r) _)]
  rw [cursor_bind_some (remaining_apply _)]
  rw [← hidFM, cursor_bind_some (take_pad _ _ _ _ _)]
  rw [ite_eq_right (by simp)]
  have hol : owners.length < 2 ^ 32 := by rw [hown.1]; exact hdc
  rw [cursor_bind_some (readCount_le32 hol ?h8)]
  case h8 => simp only [List.length_append, hownLen]; omega
  rw [ite_eq_right (by simp [hown.1])]
  rw [hownFM, cursor_bind_some (mapM_read_chunks (List.range owners.length)
    (owners.map fun p => le32 p.1 ++ le32 p.2) owners (by simp) (by simp)
    (fun k hk hy r => by
      simp only [List.getElem_map]
      exact readPair_enc (hown.2 _ (List.getElem_mem hy)).1 (hown.2 _ (List.getElem_mem hy)).2 r) _)]
  have hmodsRead := mapM_read_chunks (p := readModule nameBound) (rest := List.nil) ids
    ((List.range ids.length).map fun k =>
      encBlob (names.getD k List.nil) ++ (encU32Table (directs.getD k List.nil) ++ tables.getD k List.nil))
    mods (by simp) (by simp; omega) (fun k hk hy r => by
      simp only [List.getElem_map, List.getElem_range]
      obtain ⟨hn, hd, ht, hu, hdir, hdx, hdec⟩ := hmods k hy
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hd,
        List.getElem?_eq_getElem ht, Option.getD_some]
      have h := readModule_enc hu (hnamesS _ (List.getElem_mem hn)) hdx (hdirsS _ (List.getElem_mem hd)) hdec r
      have hm : BootModule.mk mods[k].name directs[k] mods[k].names mods[k].levels mods[k].terms
          mods[k].rows = mods[k] := by rw [hdir]
      rw [← hm]
      simpa [List.append_assoc] using h)
  rw [List.append_nil] at hmodsRead
  rw [cursor_bind_some hmodsRead]
  rfl

/-! ### Assembly helpers -/

theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have h : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r hi ih =>
      rw [ih, List.reverse_cons, List.append_assoc]
      congr 1
      have hi' : i < bs.data.toList.length := by rw [Array.length_toList]; exact hi
      rw [List.drop_eq_getElem_cons hi']
      simp only [List.singleton_append, List.cons.injEq, and_true, Array.getElem_toList]
      exact getElem!_pos bs.data i hi
    | case2 i r hi =>
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hi), List.append_nil]
  unfold ByteArray.toList
  rw [h 0 List.nil]
  simp

theorem utf8_toUTF8 (s : String) : utf8 s.toUTF8.toList = some s := by
  unfold utf8
  have hb : ByteArray.mk s.toUTF8.toList.toArray = s.toByteArray := by
    rw [byteArray_toList_eq, String.toUTF8_eq_toByteArray]
  rw [hb]
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  rfl


/-- A level the arena marks closed is closed in a projection whose levels are the arena's. -/
theorem levelClosed_of_arena {levels : verified_arena.Arena level_ast.Univ} {Vl : Array (LevelView Nat)}
    (hbelow : ∀ (i : Nat) (u : level_ast.Univ), arenaCell levels i = some u → i < arenaLen levels)
    (hrows : (arenaList levels).map (·.map levelView) = Vl.toList.map some) {l : U32}
    (h : Layered.Terms.LevelClosedA (arenaCell levels) l) : LevelClosed Vl l.val := by
  have hget : ∀ (i : Nat) (u : level_ast.Univ), arenaCell levels i = some u →
      Vl[i]? = some (levelView u) := by
    intro i u hu
    have hi : i < arenaLen levels := hbelow i u hu
    have e := congrArg (fun l => l[i]?) hrows
    simp only [arenaList, List.getElem?_map, List.getElem?_range hi, Option.map_some, hu,
      Array.getElem?_toList] at e
    cases hv : Vl[i]? with
    | none => rw [hv] at e; cases e
    | some v => rw [hv] at e; cases Option.some.inj e; rfl
  induction h with
  | zero hz => exact .zero (by rw [hget _ _ hz]; rfl)
  | succ hs _ ih => exact .succ (by rw [hget _ _ hs]; rfl) ih
  | max hm _ _ iha ihb => exact .max (by rw [hget _ _ hm]; rfl) iha ihb
  | imax hm _ _ iha ihb => exact .imax (by rw [hget _ _ hm]; rfl) iha ihb

/-- Two strictly increasing lists with the same elements are equal. -/
theorem eq_of_strictMono_mem : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, hm => absurd ((hm a).mp (by simp)) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, hm => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hm a).mp (by simp)) with h | h
      · exact h
      rcases List.mem_cons.mp ((hm b).mpr (by simp)) with h' | h'
      · exact h'.symm
      have := h₂.1 a h; have := h₁.1 b h'; omega
    subst hab
    congr 1
    refine eq_of_strictMono_mem h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with h | h
      · have := h₁.1 x hx; omega
      · exact h
    · rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with h | h
      · have := h₂.1 x hx; omega
      · exact h

/-- `EncodeBootstrapRegistrySpec`'s conclusion for one encoder run, over the level range bound and the
`declK` premise on `V`. -/
theorem encode_bootstrap_registry_core (hlayout : EncodeBootstrapLayoutSpec) (hkl : SortUnstableByKeyLaw)
    {input : parse.Input} {sections : Slice (U32 × Array U8 32#usize)} {toolchain : Array U8 32#usize}
    {reg : alloc.vec.Vec U8} (hv : BootstrapViewsOK input sections)
    (hbelow : ∀ (i : Nat) (u : level_ast.Univ), arenaCell input.t.u.levels i = some u →
      i < arenaLen input.t.u.levels)
    (henc : parse.artifact.io.bootstrap.encode_bootstrap_registry input sections toolchain =
      Result.ok (.Ok reg))
    {declCount : Nat}
    (hds : ∃ ds : List U32, ds.Nodup ∧ ds.length = declCount ∧
        ∀ k : U32, k ∈ ds ↔ ∃ d, lookupDeclInMap input.env.decls k = Result.ok (some d)) :
    ∃ R : RegistryProjection,
      decodeRegistry (u8ListToUInt8 reg.val) declCount (arenaLen input.env.names) = some R ∧
      BootstrapRegistryOf input sections toolchain R ∧
      ∀ V : ImageProjection,
        WriterRowsWith input (some R) V.rows →
        V.decls.toList.Pairwise (fun a b => a.name < b.name) →
        (∀ row ∈ V.decls, row.name < 2 ^ 32) →
        (∀ row ∈ V.decls, (declK row).isSome) →
        RegistryOwnership V R ∧ RegistryLevelsClosed V R := by
  obtain ⟨ids, triples, modules, hreg, hidsL, hmodL, htriM, htriN, htriS, hidsB, htriB, htriE, hsec⟩ :=
    hlayout input sections toolchain reg hkl hv henc
  have hm := hv.modulesOK
  simp only at hm
  choose inst nmStr tbl nms lvs tms rws hlk hdv het hdec hcnt hdn hlc using hm
  -- The layout spec's section data are the chosen views
  have hsec' : ∀ ord (hord : ord < sections.val.length),
      ids[ord]? = some ⟨(sections.val[ord]'hord).1.val, u8ListToUInt8 (sections.val[ord]'hord).2.val,
        provenanceByte (inst ord hord).provenance⟩ ∧
      modules[ord]? = some (encModule (nmStr ord hord).toUTF8.toList
        ((inst ord hord).direct.val.map (·.val)) (u8ListToUInt8 (tbl ord hord).val)) ∧
      (nmStr ord hord).toUTF8.toList.length < 2 ^ 32 ∧ (inst ord hord).direct.val.length < 2 ^ 32 := by
    intro ord hord
    obtain ⟨i', s', t', hl', hd', ht', hid, hmo, hsl, hdl⟩ := hsec ord hord
    rw [hlk ord hord] at hl'
    cases Option.some.inj (Result.ok_injective hl')
    rw [hdv ord hord] at hd'
    cases Option.some.inj hd'
    rw [het ord hord] at ht'
    cases Result.ok_injective ht'
    exact ⟨hid, hmo, hsl, hdl⟩
  -- Owner triples are the declaration rows of the sections
  have hru : ∀ (c : Usize) (r : Nat), r < c.val → ∃ ru : Usize, ru.val = r := fun c r hr =>
    ⟨Usize.ofNatCore r (by have := c.hBounds; omega), by simp [Usize.ofNatCore]⟩
  have hOT : ∀ t, OwnerTriple input sections t ↔ ∃ (hord : t.2.1 < sections.val.length)
      (hr : t.2.2 < (rws t.2.1 hord).length), ((rws t.2.1 hord)[t.2.2]'hr).name = t.1 := by
    intro t
    constructor
    · rintro ⟨hord, i', c, nm, hl, hc, hlt, hdecl, hnm⟩
      rw [hlk t.2.1 hord] at hl
      cases Option.some.inj (Result.ok_injective hl)
      obtain ⟨cnt, hcnt', hcv⟩ := hcnt t.2.1 hord
      rw [hcnt'] at hc
      cases Result.ok_injective hc
      have hr : t.2.2 < (rws t.2.1 hord).length := by omega
      obtain ⟨ru, hruv⟩ := hru _ t.2.2 hlt
      obtain ⟨k, hk, hkv⟩ := hdn t.2.1 hord t.2.2 hr ru hruv
      rw [hdecl ru hruv] at hk
      cases Option.some.inj (Result.ok_injective hk)
      exact ⟨hord, hr, by rw [← hkv, hnm]⟩
    · rintro ⟨hord, hr, hname⟩
      obtain ⟨cnt, hcnt', hcv⟩ := hcnt t.2.1 hord
      obtain ⟨ru, hruv⟩ := hru cnt t.2.2 (by omega)
      obtain ⟨k, hk, hkv⟩ := hdn t.2.1 hord t.2.2 hr ru hruv
      refine ⟨hord, inst t.2.1 hord, cnt, k, hlk t.2.1 hord, hcnt', by omega, fun ix hix => ?_, by rw [hkv, hname]⟩
      have : ix = ru := UScalar.eq_of_val_eq (hix.trans hruv.symm)
      rw [this]; exact hk
  have hdecDet : ∀ ord (hord : ord < sections.val.length) (i' : parse.artifact.Installed) (t' : Slice U8)
      ns ls ts rs,
      lookupArtifactInMap input.views.artifacts (sections.val[ord]'hord).1 = Result.ok (some i') →
      storage.packed.MappedArtifactRows.encoded_tables i'.rows = Result.ok t' →
      decodeArtifactTables (arenaLen input.env.names) (u8ListToUInt8 t'.val) = some (ns, ls, ts, rs) →
      rs = rws ord hord := by
    intro ord hord i' t' ns ls ts rs hl ht hd
    rw [hlk ord hord] at hl
    cases Option.some.inj (Result.ok_injective hl)
    rw [het ord hord] at ht
    cases Result.ok_injective ht
    rw [hdec ord hord] at hd
    cases hd
    rfl
  -- Owner names are the declared keys, once each
  have hNameMem : ∀ m, m ∈ triples.map (·.1) ↔ ∃ (k : U32) (d : env.Decl),
      lookupDeclInMap input.env.decls k = Result.ok (some d) ∧ k.val = m := by
    intro m
    constructor
    · intro hm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hord, hr, hname⟩ := (hOT t).mp ((htriM t).mp ht)
      obtain ⟨k, d, hk, hl⟩ := hv.ownersDeclared t.2.1 hord (inst t.2.1 hord) (tbl t.2.1 hord)
        (nms t.2.1 hord) (lvs t.2.1 hord) (tms t.2.1 hord) (rws t.2.1 hord) (hlk _ _) (het _ _) (hdec _ _)
        _ (List.getElem_mem hr)
      exact ⟨k, d, hl, by rw [hk, hname]⟩
    · rintro ⟨k, d, hl, rfl⟩
      obtain ⟨ord, hord, i', t', ns, ls, ts, rs, r, hr, hl', ht', hd', hname⟩ := hv.ownersComplete k d hl
      have hrs := hdecDet ord hord i' t' ns ls ts rs hl' ht' hd'
      subst hrs
      exact List.mem_map.mpr ⟨(k.val, ord, r), (htriM _).mpr ((hOT _).mpr ⟨hord, hr, hname⟩), rfl⟩
  have hNamesNodup : (triples.map (·.1)).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) htriN
    obtain ⟨ho1, hr1, hn1⟩ := (hOT x).mp ((htriM x).mp hx)
    obtain ⟨ho2, hr2, hn2⟩ := (hOT y).mp ((htriM y).mp hy)
    obtain ⟨heo, her⟩ := hv.ownersUnique x.2.1 y.2.1 ho1 ho2 (inst _ ho1) (inst _ ho2) (tbl _ ho1)
      (tbl _ ho2) _ _ _ _ _ _ (rws _ ho1) (rws _ ho2) x.2.2 y.2.2 hr1 hr2 (hlk _ _) (hlk _ _) (het _ _)
      (het _ _) (hdec _ _) (hdec _ _) (by rw [hn1, hn2, hxy])
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    simp only at heo her hxy
    subst heo her hxy
    rfl
  obtain ⟨ds, hdsN, hdsL, hdsM⟩ := hds
  have hcount : triples.length = declCount := by
    have hperm : (triples.map (·.1)).Perm (ds.map (·.val)) := by
      rw [List.perm_ext_iff_of_nodup hNamesNodup
        (List.Nodup.map (fun a b h => UScalar.eq_of_val_eq h) hdsN)]
      intro m
      rw [hNameMem m]
      constructor
      · rintro ⟨k, d, hl, rfl⟩
        exact List.mem_map.mpr ⟨k, (hdsM k).mpr ⟨d, hl⟩, rfl⟩
      · intro hm
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        obtain ⟨d, hl⟩ := (hdsM k).mp hk
        exact ⟨k, d, hl, rfl⟩
    have := hperm.length_eq
    simp only [List.length_map] at this
    rw [this, hdsL]
  -- The registry's per-section lists
  obtain ⟨names, hnamesD⟩ : ∃ l : List (List UInt8),
      l = List.ofFn (n := sections.val.length) fun i => (nmStr i i.2).toUTF8.toList := ⟨_, rfl⟩
  obtain ⟨directs, hdirsD⟩ : ∃ l : List (List Nat),
      l = List.ofFn (n := sections.val.length) fun i => (inst i i.2).direct.val.map (·.val) := ⟨_, rfl⟩
  obtain ⟨tables, htabsD⟩ : ∃ l : List (List UInt8),
      l = List.ofFn (n := sections.val.length) fun i => u8ListToUInt8 (tbl i i.2).val := ⟨_, rfl⟩
  obtain ⟨mods, hmodsD⟩ : ∃ l : List BootModule,
      l = List.ofFn (n := sections.val.length) fun i => BootModule.mk (nmStr i i.2)
        ((inst i i.2).direct.val.map (·.val)) (nms i i.2) (lvs i i.2) (tms i i.2) (rws i i.2) := ⟨_, rfl⟩
  have hnamesL : names.length = sections.val.length := by rw [hnamesD]; simp
  have hdirsL : directs.length = sections.val.length := by rw [hdirsD]; simp
  have htabsL : tables.length = sections.val.length := by rw [htabsD]; simp
  have hmodsL : mods.length = sections.val.length := by rw [hmodsD]; simp
  have hnamesG : ∀ k (hk : k < names.length), names[k] = (nmStr k (by omega)).toUTF8.toList := by
    intro k hk; subst hnamesD; simp [List.getElem_ofFn]
  have hdirsG : ∀ k (hk : k < directs.length),
      directs[k] = (inst k (by omega)).direct.val.map (·.val) := by
    intro k hk; subst hdirsD; simp [List.getElem_ofFn]
  have htabsG : ∀ k (hk : k < tables.length), tables[k] = u8ListToUInt8 (tbl k (by omega)).val := by
    intro k hk; subst htabsD; simp [List.getElem_ofFn]
  have hmodsG : ∀ k (hk : k < mods.length), mods[k] = BootModule.mk (nmStr k (by omega))
      ((inst k (by omega)).direct.val.map (·.val)) (nms k (by omega)) (lvs k (by omega))
      (tms k (by omega)) (rws k (by omega)) := by
    intro k hk; subst hmodsD; simp [List.getElem_ofFn]
  have hmodEq : modules = ((List.range ids.length).filterMap fun k => do
      let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
      pure (encBlob n ++ encU32Table d ++ t)) := by
    have hfm : ((List.range ids.length).filterMap fun k => do
          let n ← names[k]?; let d ← directs[k]?; let t ← tables[k]?
          pure (encBlob n ++ encU32Table d ++ t)) =
        (List.range ids.length).map fun k =>
          encBlob (names.getD k List.nil) ++ encU32Table (directs.getD k List.nil) ++ tables.getD k List.nil := by
      rw [← List.filterMap_eq_map]
      apply List.filterMap_congr
      intro k hk
      have hk' := List.mem_range.mp hk
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < names.length by omega),
        List.getElem?_eq_getElem (show k < directs.length by omega),
        List.getElem?_eq_getElem (show k < tables.length by omega)]
    rw [hfm]
    apply List.ext_getElem?
    intro k
    by_cases hk : k < sections.val.length
    · rw [(hsec' k hk).2.1, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
        List.getD_eq_getElem (hn := by omega), List.getD_eq_getElem (hn := by omega),
        List.getD_eq_getElem (hn := by omega), hnamesG, hdirsG, htabsG]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  -- Decoding the layout
  have htc : (u8ListToUInt8 toolchain.val).length = 32 := by
    simp [u8ListToUInt8, toolchain.property]
  have hidsOK : ∀ i ∈ ids, i.digest.length = 32 ∧ i.provenance ≤ 2 ∧ i.module < 2 ^ 32 := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    have hk' : k < sections.val.length := by omega
    have e : ids[k] = ⟨(sections.val[k]'hk').1.val, u8ListToUInt8 (sections.val[k]'hk').2.val,
        provenanceByte (inst k hk').provenance⟩ :=
      Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (hsec' k hk').1)
    rw [e]
    refine ⟨by simp [u8ListToUInt8, (sections.val[k]'hk').2.property], ?_, ?_⟩
    · cases (inst k hk').provenance <;> simp [provenanceByte]
    · have := (sections.val[k]'hk').1.hBounds; simpa using this
  have hdecR := decodeRegistry_bootLayout (u8ListToUInt8 toolchain.val) ids
    (triples.map fun t => (t.2.1, t.2.2)) names directs tables mods declCount (arenaLen input.env.names)
    htc hidsOK
    ⟨by simp [hcount], fun p hp => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp; exact htriE t ht⟩
    ⟨by omega, by omega, by omega, by omega⟩
    (fun k hk => by
      have hk' : k < sections.val.length := by omega
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hnamesG, hmodsG]; exact utf8_toUTF8 _
      · rw [hdirsG, hmodsG]
      · rw [hdirsG]; intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        have := y.hBounds; simpa using this
      · rw [htabsG, hmodsG]; exact hdec k hk')
    ⟨by omega, by omega, fun nm hnm => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnm
        rw [hnamesG]; exact (hsec' k (by omega)).2.2.1,
      fun d hd => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
        rw [hdirsG, List.length_map]; exact (hsec' k (by omega)).2.2.2⟩
  refine ⟨⟨u8ListToUInt8 toolchain.val, ids, triples.map fun t => (t.2.1, t.2.2), mods⟩,
    by rw [hreg, hmodEq]; exact hdecR, ⟨rfl, hidsL, hmodsL, fun ord hord => ?_⟩, ?_⟩
  · exact ⟨inst ord hord, nmStr ord hord, tbl ord hord, nms ord hord, lvs ord hord, tms ord hord,
      rws ord hord, hlk ord hord, hdv ord hord, het ord hord, hdec ord hord, (hsec' ord hord).1,
      by rw [List.getElem?_eq_getElem (show ord < mods.length by omega), hmodsG]⟩
  intro V hrows hasc hbnd hsome
  have hVdecls : ∀ k : U32, observe (lookupDeclInMap input.env.decls k) =
      match V.decls.find? (·.name = k.val) with
      | some row => match declK row with | some d => .present d | none => .nonreturn
      | none => .absent := hrows.decls
  -- `V`'s names are the declared keys
  have hVmem : ∀ m, m ∈ V.decls.toList.map (·.name) ↔ ∃ (k : U32) (d : env.Decl),
      lookupDeclInMap input.env.decls k = Result.ok (some d) ∧ k.val = m := by
    intro m
    constructor
    · intro hm
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
      have hrowA : row ∈ V.decls := Array.mem_toList_iff.mp hrow
      obtain ⟨k, hkv⟩ : ∃ k : U32, k.val = row.name :=
        ⟨U32.ofNatCore row.name (hbnd row hrowA), by simp [U32.ofNatCore]⟩
      have hk := hVdecls k
      cases hf : V.decls.find? (·.name = k.val) with
      | none =>
        exact absurd (Array.find?_eq_none.mp hf row hrowA) (by simp [hkv])
      | some row' =>
        have hrow'mem := Array.mem_of_find?_eq_some hf
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hsome row' hrow'mem)
        rw [hf] at hk
        simp only [hd] at hk
        exact ⟨k, d, observe_present.mp hk, hkv⟩
    · rintro ⟨k, d, hl, rfl⟩
      have hk := hVdecls k
      rw [observe_present.mpr hl] at hk
      cases hf : V.decls.find? (·.name = k.val) with
      | none => rw [hf] at hk; cases hk
      | some row =>
        have hn : row.name = k.val := by simpa using Array.find?_some hf
        exact List.mem_map.mpr ⟨row, Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf), hn⟩
  have hVnodup : (V.decls.toList.map (·.name)).Nodup :=
    (List.pairwise_map.mpr hasc).imp (fun h => Nat.ne_of_lt h)
  have hLV : triples.map (·.1) = V.decls.toList.map (·.name) := by
    have hperm : (triples.map (·.1)).Perm (V.decls.toList.map (·.name)) := by
      rw [List.perm_ext_iff_of_nodup hNamesNodup hVnodup]
      intro m; rw [hNameMem, hVmem]
    refine eq_of_strictMono_mem (((List.pairwise_map.mpr htriS).and hNamesNodup).imp
      fun h => Nat.lt_of_le_of_ne h.1 h.2) (List.pairwise_map.mpr hasc) (fun m => hperm.mem_iff)
  have hlenTV : triples.length = V.decls.size := by
    have := congrArg List.length hLV
    simpa using this
  refine ⟨⟨by simp [hlenTV], ?_, ?_⟩, ?_⟩
  · rintro o r n ⟨m, row, hm, hrow, hname⟩
    have ho : o < sections.val.length := by
      have := (List.getElem?_eq_some_iff.mp hm).1; simp only at this; omega
    have hmo : m = mods[o]'(by omega) := by
      have := (List.getElem?_eq_some_iff.mp hm).2; exact this.symm
    rw [hmo, hmodsG] at hrow
    obtain ⟨hr, hrow⟩ := List.getElem?_eq_some_iff.mp hrow
    have hOTt : OwnerTriple input sections (n, o, r) :=
      (hOT _).mpr ⟨ho, hr, by rw [hrow]; exact hname⟩
    obtain ⟨i, hi, hti⟩ := List.getElem_of_mem ((htriM _).mpr hOTt)
    refine ⟨i, ?_, ?_⟩
    · have hfeq : V.decls.findIdx? (·.name = n) =
          V.decls.toList.findIdx? (fun r => decide (r.name = n)) := by cases V.decls; simp
      rw [recordOf, hfeq, List.findIdx?_eq_some_iff_getElem]
      have hiV : i < V.decls.toList.length := by simp [← hlenTV]; exact hi
      have hni : (V.decls.toList[i]'hiV).name = n := by
        have := congrArg (fun l => l[i]?) hLV
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiV,
          Option.map_some, Option.some.injEq] at this
        rw [← this, hti]
      refine ⟨hiV, by simpa using hni, fun j hj => ?_⟩
      have hjV : j < V.decls.toList.length := by omega
      intro hjn
      have hjn' : (V.decls.toList[j]'hjV).name = n := by simpa using hjn
      have hnd := List.nodup_iff_injective_get.mp hVnodup
      have : (⟨j, by simpa using hjV⟩ : Fin (V.decls.toList.map (·.name)).length) = ⟨i, by simpa using hiV⟩ :=
        hnd (by simp only [List.get_eq_getElem, List.getElem_map]; rw [hjn', hni])
      simp at this; omega
    · simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hti, Option.map_some]
  · intro i hi
    have hiT : i < triples.length := by omega
    have hiV : i < V.decls.toList.length := by simpa using hi
    obtain ⟨hord, hr, hname⟩ := (hOT _).mp ((htriM _).mp (List.getElem_mem hiT))
    have hni : (V.decls.toList[i]'hiV).name = (triples[i]'hiT).1 := by
      have := congrArg (fun l => l[i]?) hLV
      simp only [List.getElem?_map, List.getElem?_eq_getElem hiT, List.getElem?_eq_getElem hiV,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    refine ⟨(triples[i]'hiT).2.1, (triples[i]'hiT).2.2, V.decls[i], ?_, by simp, ?_⟩
    · simp only [List.getElem?_map, List.getElem?_eq_getElem hiT, Option.map_some]
    · refine ⟨mods[(triples[i]'hiT).2.1]'(by omega), (rws _ hord)[(triples[i]'hiT).2.2]'hr,
        List.getElem?_eq_getElem (show (triples[i]'hiT).2.1 < mods.length by omega), ?_, ?_⟩
      · rw [hmodsG]; exact List.getElem?_eq_getElem hr
      · rw [hname]; simpa using hni.symm
  · intro m hm e he he0
    obtain ⟨o, ho, rfl⟩ := List.getElem_of_mem hm
    have ho' : o < mods.length := ho
    change e ∈ (mods[o]'ho').levels at he
    rw [hmodsG] at he
    obtain ⟨l, hl, hcl⟩ := hlc o (by omega) e he he0
    rw [← hl]
    exact levelClosed_of_arena hbelow hrows.levels hcl

/-! ### 4. Assembly -/

/-- `EncodeBootstrapRegistrySpec` from the layout spec and the decoder round trip; the owner order
is the declaration order of `V` (`WriterRowsWith`, ascending `V.decls`), which gives
`RegistryOwnership`, and the levels of the decoded tables are `V`'s closed levels. -/
theorem encode_bootstrap_registry_of_parts (hlayout : EncodeBootstrapLayoutSpec) :
    EncodeBootstrapRegistrySpec := by
  intro hkl input sections toolchain reg hv henc declCount hds
  exact encode_bootstrap_registry_core hlayout hkl hv hv.levelsBelow henc hds

end Layered.Check
