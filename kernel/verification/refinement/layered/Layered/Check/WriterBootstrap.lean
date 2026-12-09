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


/-! ### 4. Assembly -/

/-- `EncodeBootstrapRegistrySpec` from the layout spec and the decoder round trip; the owner order
is the declaration order of `V` (`WriterRowsWith`, ascending `V.decls`), which gives
`RegistryOwnership`, and the levels of the decoded tables are `V`'s closed levels. -/
theorem encode_bootstrap_registry_of_parts (hlayout : EncodeBootstrapLayoutSpec) :
    EncodeBootstrapRegistrySpec := by
  sorry

end Layered.Check
