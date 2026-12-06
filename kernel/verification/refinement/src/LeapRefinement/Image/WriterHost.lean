module

public import LeapRefinement.Image.Writer
public import LeapRefinement.Image.PageCache

/-!
# Host readings of the base encoder

The encoder reads its input's tables through declarations without a law in the generated image
(`storage/producer.rs`). Each premise here states what one of them returns, in terms of what the
Rust function reads, at every argument it quantifies over.

- `UncachedReadLaw`: `Arena::with_uncached` and its three generated specialisations call their
  closure once, on entry `i` as `with_uncached` reads it (`UncachedEntry`): past the base, the
  arena's own tail; in the base, a materialized value, else at or past the image prefix the value
  `get_packed` returns, else record `i` decoded alone. Each reading is stated for a base whose
  cache is in a given family (`ProvAt`), and the decoded record is that family's decoder's.
- `DeclVisitLaw`: `Map::try_for_each_sorted_uncached` at `write_decls` runs the callback, in
  order, on the unshadowed, unremoved flat entries in position order, each as `with_uncached` reads
  it, together with the local entries, sorted by key with ties kept in that order; it stops at the
  first error. The pool, the declaration index and the writer it returns are the fold's.
- `OverriddenLaw`, `SortedLocalLaw`: the two readings of the local map and the removed set.
- `ImagePrefixLaw`: for a base whose cache is in a given family, `image_prefix` returns that
  family's image and the base's prefix length exactly when the base has no materialized value and
  a flat part with a cache.
- `PtrEqLaw`: a `true` reply of `Arc::ptr_eq` on two images is one allocation, so one image. A
  `false` reply says nothing.

These leave unrelated the page-cache effects of the reads, allocation and timing, and panics. The
prefix reading equates a read of record `i` now with `dec.decode image i` of the model's image
value, and `FlatVisited` gives one value for the visit's two reads of each flat entry, for its key
and for the callback (`storage/producer.rs:104–110`, `:117–120`): both hold under stable backing,
as `PagesReturn` does.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- A base's image cache, if it has one, is in the given family: the caches of one `Pages.new`
call of `dec` over `image` with `len` records. -/
def ProvAt {D T : Type} (dec : Kernel.storage.Decoder D T) (image : alloc.sync.Arc Kernel.flat.Image)
    (len : Usize) (b : Kernel.storage.Base T) : Prop :=
  ∀ fl p, b.flat = some fl → fl.pages = some p → PagesHandle dec image len p

/-- Entry `i` of a base as `Base::with_uncached` reads it (`storage/producer.rs:19–29`), for a
base whose cache is in the family of `dec` over `image`: a materialized value, else at or past the
image prefix the value `get_packed` returns, else record `i` decoded alone. -/
def UncachedBase {D T : Type} (dec : Kernel.storage.Decoder D T) (image : alloc.sync.Arc Kernel.flat.Image)
    (b : Kernel.storage.Base T) (i : Usize) (v : T) : Prop :=
  (∃ h : i.val < b.values.val.length, v = b.values.val[i.val]) ∨
  (b.values.val.length ≤ i.val ∧ ∃ fl, b.flat = some fl ∧
    ((fl.prefix_len.val ≤ i.val ∧ Kernel.storage.Base.get_packed b i = Result.ok (some v)) ∨
     (i.val < fl.prefix_len.val ∧ (∃ p, fl.pages = some p) ∧ dec.decode image i = Result.ok v)))

/-- Entry `i` of an arena as `Arena::with_uncached` reads it (`storage/producer.rs:39–45`). -/
def UncachedEntry {D T : Type} (dec : Kernel.storage.Decoder D T) (image : alloc.sync.Arc Kernel.flat.Image)
    (a : Kernel.verified_arena.Arena T) (i : Usize) (v : T) : Prop :=
  if i.val < a.base.len.val then UncachedBase dec image a.base i v
  else a.tail.val[i.val - a.base.len.val]? = some v

/-- `Arena::with_uncached` calls its closure once, on the entry it reads, for an arena whose cache
is in a given family. The specialisations relate the parts of the result their callers read: the
record and the captures each caller takes back. -/
def UncachedReadLaw : Prop :=
  (∀ {D T R T2 : Type} (dec : Kernel.storage.Decoder D T) (image : alloc.sync.Arc Kernel.flat.Image)
      (len : Usize) (inst : core.ops.function.FnOnce T2 T R) (a : Kernel.verified_arena.Arena T)
      (i : Usize) (c : T2) (r : R), ProvAt dec image len a.base →
      _root_.storage.producer.Arena.with_uncached inst a i c = Result.ok r →
      ∃ v, UncachedEntry dec image a i v ∧ inst.call_once c v = Result.ok r) ∧
  (∀ {D W : Type} (dec : Kernel.storage.Decoder D Kernel.expr_ast.Node)
      (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
      (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W)
      (a : Kernel.verified_arena.Arena Kernel.expr_ast.Node) (i : Usize)
      (c : Kernel.snapshot.encode.write_nodes.closure W) r, ProvAt dec image len a.base →
      _root_.storage.producer.Arena.with_uncached0NodeTupleU32U32U32U32write_nodesclosure wi si a i c =
        Result.ok r →
      ∃ v r', UncachedEntry dec image a i v ∧
        Kernel.snapshot.encode.write_nodes.closure.Insts.CoreOpsFunctionFnOnceTupleShared4NodeTupleU32U32U32U32.call_once
          wi si c v = Result.ok r' ∧
        r.1 = r'.1 ∧ r.2.1.2.2.1 = r'.2.1.2.2.1 ∧ r.2.2.2.2.2 = r'.2.2.2.2.2) ∧
  (∀ {D W : Type} (dec : Kernel.storage.Decoder D Kernel.env.NameKey)
      (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
      (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W)
      (a : Kernel.verified_arena.Arena Kernel.env.NameKey) (i : Usize)
      (c : Kernel.snapshot.encode.write_names.closure W) r, ProvAt dec image len a.base →
      _root_.storage.producer.Arena.with_uncached0NameKeyTupleArrayU328U32U32write_namesclosure wi si a i c =
        Result.ok r →
      ∃ v r', UncachedEntry dec image a i v ∧
        Kernel.snapshot.encode.write_names.closure.Insts.CoreOpsFunctionFnOnceTupleShared3NameKeyTupleArrayU328U32U32.call_once
          wi si c v = Result.ok r' ∧
        r.1 = r'.1 ∧ r.2.2.2 = r'.2.2.2) ∧
  (∀ {D W : Type} (dec : Kernel.storage.Decoder D (alloc.sync.Arc Str))
      (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
      (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W)
      (a : Kernel.verified_arena.Arena (alloc.sync.Arc Str)) (i : Usize)
      (c : Kernel.snapshot.encode.write_names.closure.closure W) r, ProvAt dec image len a.base →
      _root_.storage.producer.Arena.with_uncached0ArcStrTupleArrayU328U32U32write_namesclosureclosure wi si a i c =
        Result.ok r →
      ∃ v r', UncachedEntry dec image a i v ∧
        Kernel.snapshot.encode.write_names.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ArcStrTupleArrayU328U32U32.call_once
          wi si c v = Result.ok r' ∧
        r.1 = r'.1 ∧ r.2.2 = r'.2.2)

/-- The local entries of a map, in any order. -/
def LocalEntries {K V : Type} (m : Kernel.storage.Map K V) (l : List (K × V)) : Prop :=
  (l.map Prod.fst).Nodup ∧ ∀ e, e ∈ l ↔ e ∈ m.«local».contents.entries

/-- Whether a key is shadowed by a local entry or removed. -/
def Shadowed {K V : Type} (m : Kernel.storage.Map K V) (k : K) : Prop :=
  (∃ v, (k, v) ∈ m.«local».contents.entries) ∨ k ∈ m.removed.map.contents.entries.map Prod.fst

open Classical in
/-- The flat entries `try_for_each_sorted_uncached` visits: every entry of the flat base, in
position order, as `with_uncached` reads it, without the shadowed or removed ones. -/
noncomputable def FlatVisited {D K V : Type} (dec : Kernel.storage.Decoder D (K × V))
    (image : alloc.sync.Arc Kernel.flat.Image) (m : Kernel.storage.Map K V) (l : List (K × V)) : Prop :=
  ∃ vs : List (K × V),
    (match m.flat with
     | none => vs = []
     | some fa => vs.length = fa.entries.len.val ∧
        ∀ i (h : i < vs.length), UncachedBase dec image fa.entries ⟨BitVec.ofNat _ i⟩ vs[i]) ∧
    l = vs.filter (fun e => decide (¬ Shadowed m e.1))

/-- A map's flat cache, if it has one, is in the given family. -/
def MapProvAt {D K V : Type} (dec : Kernel.storage.Decoder D (K × V)) (image : alloc.sync.Arc Kernel.flat.Image)
    (len : Usize) (m : Kernel.storage.Map K V) : Prop :=
  ∀ fa, m.flat = some fa → ProvAt dec image len fa.entries

/-- The callback of `write_decls` run on entries in order, stopping at the first error. -/
noncomputable def visitFold {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) :
    List (U32 × alloc.sync.Arc Kernel.env.Decl) → Kernel.snapshot.encode.write_decls.closure W →
    Result (core.result.Result Unit core.io.error.Error × Kernel.snapshot.encode.write_decls.closure W)
  | [], c => Result.ok (.Ok (), c)
  | e :: es, c => do
    let (r, c', _) ←
      Kernel.snapshot.encode.write_decls.closure.Insts.CoreOpsFunctionFnMutPairShared4U32Shared5ArcDeclResultTupleError.call_mut
        wi si c e
    match r with
    | .Ok _ => visitFold wi si es c'
    | .Err err => Result.ok (.Err err, c')

/-- `try_for_each_sorted_uncached` at `write_decls` (`storage/producer.rs:89–124`), for a map whose
flat cache is in a given family: the pool and the writer it returns, and the declaration index
after a success, are those of the callback run in order on the visited entries. -/
def DeclVisitLaw : Prop :=
  ∀ {D W : Type} (dec : Kernel.storage.Decoder D (U32 × alloc.sync.Arc Kernel.env.Decl))
    (image : alloc.sync.Arc Kernel.flat.Image) (len : Usize)
    (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W)
    (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl))
    (c : Kernel.snapshot.encode.write_decls.closure W) r c0 c1 c2 c3, MapProvAt dec image len m →
    _root_.storage.producer.Map.try_for_each_sorted_uncached0U32ArcDeclErrorwrite_declsclosure
      Kernel.U32.Insts.CoreHashHash core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash
      core.cmp.OrdU32 core.clone.CloneU32 wi si m c = Result.ok (r, c0, c1, c2, c3) →
    ∃ flat loc cf, FlatVisited dec image m flat ∧ LocalEntries m loc ∧
      visitFold wi si ((flat ++ loc).mergeSort (fun a b => decide (a.1.val ≤ b.1.val))) c = Result.ok (r, cf) ∧
      c0.1 = cf.1 ∧ c3.2.2.2 = cf.2.2.2 ∧ (r = .Ok () → c2.2.2.1 = cf.2.2.1)

/-- `Map::is_overridden_or_removed` (`storage/producer.rs:56–58`). -/
def OverriddenLaw : Prop :=
  ∀ (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) (k : U32) (b : Bool),
    _root_.storage.producer.Map.is_overridden_or_removed Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash m k = Result.ok b →
    (b = true ↔ Shadowed m k)

/-- `Map::sorted_local_entries` (`storage/producer.rs:61–68`): the local entries, by ascending key. -/
def SortedLocalLaw : Prop :=
  ∀ (m : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)) v,
    _root_.storage.producer.Map.sorted_local_entries Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash core.cmp.OrdU32 m = Result.ok v →
    LocalEntries m v.val ∧ (v.val.map fun e => e.1.val).Pairwise (· < ·)

/-- `Arena::image_prefix` and `Map::image_prefix` (`storage/producer.rs:9–16`, `:34–36`, `:50–53`),
for a base whose cache is in the family over `image`: `none` exactly when the base has a
materialized value or no flat part with a cache, else that image and the base's prefix length. -/
def ImagePrefixBase {T : Type} (image : alloc.sync.Arc Kernel.flat.Image) (b : Kernel.storage.Base T)
    (r : Option (alloc.sync.Arc Kernel.flat.Image × Usize)) : Prop :=
  match r with
  | none => ¬ (b.values.val = [] ∧ ∃ fl p, b.flat = some fl ∧ fl.pages = some p)
  | some (img, n) => img = image ∧ b.values.val = [] ∧
      ∃ fl p, b.flat = some fl ∧ fl.pages = some p ∧ n = fl.prefix_len

def ImagePrefixLaw : Prop :=
  (∀ {D T : Type} (dec : Kernel.storage.Decoder D T) (image : alloc.sync.Arc Kernel.flat.Image)
      (len : Usize) (a : Kernel.verified_arena.Arena T) r, ProvAt dec image len a.base →
    _root_.storage.producer.Arena.image_prefix a = Result.ok r → ImagePrefixBase image a.base r) ∧
  (∀ {D K V : Type} (dec : Kernel.storage.Decoder D (K × V)) (image : alloc.sync.Arc Kernel.flat.Image)
      (len : Usize) (hk : core.hash.Hash K) (ek : core.cmp.Eq K) (sk : Kernel.storage.StableHash K)
      (m : Kernel.storage.Map K V) r, MapProvAt dec image len m →
    _root_.storage.producer.Map.image_prefix hk ek sk m = Result.ok r →
    match m.flat with
    | none => r = none
    | some fa => ImagePrefixBase image fa.entries r)

/-- `Arc::ptr_eq` on the images `shared_base_image` compares: a `true` reply is one allocation, so
one image. -/
def PtrEqLaw : Prop :=
  ∀ (a b : alloc.sync.Arc Kernel.flat.Image),
    alloc.sync.Arc.ptr_eq alloc.alloc.Global a b = Result.ok true → a = b

end Leap.Image
