//! Elaboration data beyond kernel terms, from `TermElab.lean meta`.
use crate::expr::BI;
use crate::meta::discr::{FlatArrays, FlatNode, FlatTrie, Key, KeyRec};
use crate::name::{Name, Names};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::Value;
use std::io::BufRead;

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Red {
    Reducible,
    Semireducible,
    Irreducible,
    ImplicitReducible,
    InstanceReducible,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct InstEntry {
    pub name: Name,
    pub class: Name,
    pub prio: u32,
    pub synth_order: std::rc::Rc<Vec<u32>>,
    pub scope: Option<Name>,
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct ClassInfo {
    pub out_params: Vec<u32>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct FieldInfo {
    pub name: Name,
    pub proj_fn: Name,
    pub subobject: Option<Name>,
    pub bi: BI,
    pub default: Option<Name>,
    pub inherited_default: Option<Name>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ParentInfo {
    pub struct_name: Name,
    pub subobject: bool,
    pub proj_fn: Name,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct StructInfo {
    pub field_names: Vec<Name>,
    pub fields: Vec<FieldInfo>,
    pub parents: Vec<ParentInfo>,
    pub resolution_order: Vec<Name>,
}

impl StructInfo {
    pub fn field(&self, n: Name) -> Option<&FieldInfo> {
        self.fields.iter().find(|f| f.name == n)
    }
    pub fn field_index(&self, n: Name) -> Option<usize> {
        self.field_names.iter().position(|f| *f == n)
    }
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct ProjInfo {
    pub ctor: Name,
    pub nparams: u32,
    pub i: u32,
    pub from_class: bool,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct MatcherInfo {
    pub num_params: u32,
    pub num_discrs: u32,
    pub alt_num_params: Vec<u32>,
    pub uelim_pos: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum CoeKind {
    Coe,
    CoeFun,
    CoeSort,
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct CoeInfo {
    pub kind: CoeKind,
    pub num_args: u32,
    pub coercee: u32,
}

/// A simp theorem as the data is read.
pub struct SimpThm {
    /// The declaration the theorem comes from (what `-x` erases).
    pub origin: Name,
    /// Whether the theorem is the declaration used right to left (`@[simp ←]`).
    pub inv: bool,
    /// The equation's proof: the declaration or an auxiliary lemma from preprocessing.
    pub proof: Name,
    pub prio: u32,
    pub post: bool,
    pub perm: bool,
    pub rfl: bool,
    pub scope: Option<Name>,
    /// The discrimination tree path of the left side.
    pub keys: Vec<crate::meta::discr::Key>,
}

/// A simp set (`@[simp]` and the sets registered with `register_simp_attr`) as the data is read, which
/// [`Info::save`] writes to `simp.bin` for [`SimpSets`] to read in place.
#[derive(Default)]
pub struct SimpSet {
    pub thms: Vec<SimpThm>,
    pub pre: crate::meta::discr::Trie,
    pub post: crate::meta::discr::Trie,
    /// Declarations unfolded by the set, with the namespace that scopes them.
    pub unfold: Vec<(Name, Option<Name>)>,
    /// The equation lemmas of definitions in the set.
    pub unfold_thms: FxHashMap<Name, Vec<Name>>,
}

/// A fingerprint of the sources of the types `Info` is written as, which `elab.bin` records: data written by an
/// elaborator whose types differ is refused rather than misread.
const SCHEMA: u64 = fnv(include_bytes!("info.rs")) ^ fnv(include_bytes!("meta/discr.rs")).rotate_left(1);

const fn fnv(b: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < b.len() {
        h = (h ^ b[i] as u64).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h
}

/// A simp theorem in `simp.bin`.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct ThmRec {
    origin: u32,
    proof: u32,
    prio: u32,
    /// The scope, or `u32::MAX`.
    scope: u32,
    keys_start: u32,
    keys_len: u32,
    /// `INV | POST | PERM | RFL`.
    flags: u32,
}

const INV: u32 = 1;
const POST: u32 = 2;
const PERM: u32 = 4;
const RFL: u32 = 8;

/// A simp set in `simp.bin`: its name and ranges of the file's arrays.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct SetRec {
    name: u32,
    thms: [u32; 2],
    pre: [u32; 2],
    post: [u32; 2],
    unfold: [u32; 2],
    unfold_thms: [u32; 2],
}

/// The equation lemmas of a definition in `simp.bin`: a range of its names.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct UnfoldThms {
    name: Name,
    start: u32,
    len: u32,
}

/// A theorem of a simp set.
#[derive(Clone, Copy)]
pub struct SetThm {
    /// The declaration the theorem comes from (what `-x` erases).
    pub origin: Name,
    /// Whether the theorem is the declaration used right to left (`@[simp ←]`).
    pub inv: bool,
    /// The equation's proof: the declaration or an auxiliary lemma from preprocessing.
    pub proof: Name,
    pub prio: u32,
    pub perm: bool,
    pub rfl: bool,
    pub scope: Option<Name>,
}

/// A simp set read in place from `simp.bin`.
pub struct FlatSet {
    thms: &'static [ThmRec],
    keys: &'static [KeyRec],
    pub pre: FlatTrie<'static>,
    pub post: FlatTrie<'static>,
    /// Declarations unfolded by the set, with the namespace that scopes them (`u32::MAX` for none).
    unfold: &'static [[Name; 2]],
    /// Sorted by name.
    unfold_thms: &'static [UnfoldThms],
    unfold_names: &'static [Name],
}

impl FlatSet {
    pub fn thm(&self, i: u32) -> SetThm {
        let t = &self.thms[i as usize];
        SetThm {
            origin: Name(t.origin),
            inv: t.flags & INV != 0,
            proof: Name(t.proof),
            prio: t.prio,
            perm: t.flags & PERM != 0,
            rfl: t.flags & RFL != 0,
            scope: (t.scope != u32::MAX).then_some(Name(t.scope)),
        }
    }
    /// The discrimination tree path of theorem `i`'s left side.
    pub fn keys(&self, i: u32) -> Vec<Key> {
        let t = &self.thms[i as usize];
        self.keys[t.keys_start as usize..(t.keys_start + t.keys_len) as usize].iter().map(|&k| Key::of_rec(k)).collect()
    }
    /// Declarations unfolded by the set, with the namespace that scopes them.
    pub fn unfold(&self) -> impl Iterator<Item = (Name, Option<Name>)> + '_ {
        self.unfold.iter().map(|&[n, s]| (n, (s.0 != u32::MAX).then_some(s)))
    }
    /// The equation lemmas of definition `c` in the set.
    pub fn unfold_thms(&self, c: Name) -> Option<&'static [Name]> {
        let u = self.unfold_thms;
        let i = u.binary_search_by_key(&c, |x| x.name).ok()?;
        Some(&self.unfold_names[u[i].start as usize..(u[i].start + u[i].len) as usize])
    }
}

/// The simp sets by name, mapped from `simp.bin`.
#[derive(Default)]
pub struct SimpSets(FxHashMap<Name, FlatSet>);

impl SimpSets {
    pub fn get(&self, n: &Name) -> Option<&FlatSet> {
        self.0.get(n)
    }
    pub fn contains_key(&self, n: &Name) -> bool {
        self.0.contains_key(n)
    }
    pub fn values(&self) -> impl Iterator<Item = &FlatSet> {
        self.0.values()
    }
    /// Write `sets` to `path`, after the stamp of the snapshot whose name table holds their names and the
    /// fingerprint of the types they are written as: a header, a directory of the arrays below as byte ranges,
    /// then the arrays.
    fn save(sets: &FxHashMap<Name, SimpSet>, path: &std::path::Path, stamp: u64) -> std::io::Result<()> {
        let (mut recs, mut thms, mut keys, mut tries) = (Vec::new(), Vec::new(), Vec::new(), FlatArrays::default());
        let (mut unfold, mut unfold_thms, mut unfold_names) = (Vec::new(), Vec::new(), Vec::new());
        for (&name, s) in sets {
            let thms_start = thms.len() as u32;
            for t in &s.thms {
                let flags = (t.inv as u32 * INV) | (t.post as u32 * POST) | (t.perm as u32 * PERM) | (t.rfl as u32 * RFL);
                let scope = t.scope.map_or(u32::MAX, |n| n.0);
                let (keys_start, keys_len) = (keys.len() as u32, t.keys.len() as u32);
                keys.extend(t.keys.iter().map(|k| k.rec()));
                thms.push(ThmRec { origin: t.origin.0, proof: t.proof.0, prio: t.prio, scope, keys_start, keys_len, flags });
            }
            let (p0, p1) = s.pre.flatten(&mut tries);
            let (q0, q1) = s.post.flatten(&mut tries);
            let unfold_start = unfold.len() as u32;
            unfold.extend(s.unfold.iter().map(|&(n, sc)| [n, sc.unwrap_or(Name(u32::MAX))]));
            let ut_start = unfold_thms.len() as u32;
            let mut ut: Vec<_> = s.unfold_thms.iter().collect();
            ut.sort_by_key(|(n, _)| **n);
            for (&n, ns) in ut {
                unfold_thms.push(UnfoldThms { name: n, start: unfold_names.len() as u32, len: ns.len() as u32 });
                unfold_names.extend_from_slice(ns);
            }
            recs.push(SetRec {
                name: name.0,
                thms: [thms_start, s.thms.len() as u32],
                pre: [p0, p1],
                post: [q0, q1],
                unfold: [unfold_start, s.unfold.len() as u32],
                unfold_thms: [ut_start, s.unfold_thms.len() as u32],
            });
        }
        let arrays: [&[u8]; 10] = [
            bytemuck::cast_slice(&recs),
            bytemuck::cast_slice(&thms),
            bytemuck::cast_slice(&keys),
            bytemuck::cast_slice(&tries.nodes),
            bytemuck::cast_slice(&tries.vals),
            bytemuck::cast_slice(&tries.kids),
            bytemuck::cast_slice(&tries.table),
            bytemuck::cast_slice(&unfold),
            bytemuck::cast_slice(&unfold_thms),
            bytemuck::cast_slice(&unfold_names),
        ];
        let mut out = Vec::new();
        out.extend_from_slice(&stamp.to_le_bytes());
        out.extend_from_slice(&SCHEMA.to_le_bytes());
        let mut at = 16 + 8 * arrays.len() as u32;
        for a in arrays {
            out.extend_from_slice(&at.to_le_bytes());
            out.extend_from_slice(&(a.len() as u32).to_le_bytes());
            at += a.len() as u32;
        }
        for a in arrays {
            out.extend_from_slice(a);
        }
        std::fs::write(path, out)
    }
    /// The sets `save` wrote to `path`, for the snapshot with `stamp`, mapped.
    fn map(path: &std::path::Path, stamp: u64) -> SimpSets {
        let data = crate::env::map(path);
        let word = |i: usize| u64::from_le_bytes(data[8 * i..8 * i + 8].try_into().unwrap());
        assert_eq!(word(0), stamp, "{} was built against another name table; rebuild the snapshot with build-env", path.display());
        assert_eq!(word(1), SCHEMA, "{} was written by an elaborator with other data types; rebuild it with build-meta", path.display());
        let array = |i: usize| {
            let at = |j: usize| u32::from_le_bytes(data[16 + 8 * i + 4 * j..16 + 8 * i + 4 * j + 4].try_into().unwrap()) as usize;
            &data[at(0)..at(0) + at(1)]
        };
        let recs: &[SetRec] = bytemuck::cast_slice(array(0));
        let (thms, keys): (&[ThmRec], &[KeyRec]) = (bytemuck::cast_slice(array(1)), bytemuck::cast_slice(array(2)));
        let nodes: &[FlatNode] = bytemuck::cast_slice(array(3));
        let (vals, kids, table) = (bytemuck::cast_slice(array(4)), bytemuck::cast_slice(array(5)), bytemuck::cast_slice(array(6)));
        let (unfold, unfold_thms): (&[[Name; 2]], &[UnfoldThms]) = (bytemuck::cast_slice(array(7)), bytemuck::cast_slice(array(8)));
        let unfold_names: &[Name] = bytemuck::cast_slice(array(9));
        let range = |r: [u32; 2]| r[0] as usize..(r[0] + r[1]) as usize;
        let trie = |r: [u32; 2]| FlatTrie { nodes: &nodes[range(r)], vals, kids, table };
        let sets = recs.iter().map(|r| {
            let set = FlatSet {
                thms: &thms[range(r.thms)],
                keys,
                pre: trie(r.pre),
                post: trie(r.post),
                unfold: &unfold[range(r.unfold)],
                unfold_thms: &unfold_thms[range(r.unfold_thms)],
                unfold_names,
            };
            (Name(r.name), set)
        });
        SimpSets(sets.collect())
    }
}

impl std::ops::Index<&Name> for SimpSets {
    type Output = FlatSet;
    fn index(&self, n: &Name) -> &FlatSet {
        self.get(n).expect("simp set")
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct SimprocEntry {
    pub name: Name,
    pub set: Name,
    pub post: bool,
    pub keys: Vec<crate::meta::discr::Key>,
    pub scope: Option<Name>,
}

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Info {
    /// The literals beyond `u64` in discrimination tree keys, numbered.
    pub big_lits: FxHashMap<num_bigint::BigUint, u32>,
    /// The simp sets, mapped from `simp.bin`.
    #[serde(skip)]
    pub simp_sets: SimpSets,
    /// The simp sets while the data is read, which `save` writes to `simp.bin`.
    #[serde(skip)]
    simp_data: FxHashMap<Name, SimpSet>,
    pub simprocs: Vec<SimprocEntry>,
    pub red: FxHashMap<Name, Red>,
    pub instances: Vec<InstEntry>,
    /// Discrimination tree keys of `instances`, as exported, while the data is read.
    inst_keys: Vec<Vec<crate::meta::discr::Key>>,
    /// The instance index: the discrimination tree of `instances` by their keys.
    pub inst_trie: crate::meta::discr::Trie,
    pub inst_index: FxHashMap<Name, u32>,
    pub default_instances: FxHashMap<Name, Vec<(Name, u32)>>,
    pub classes: FxHashMap<Name, ClassInfo>,
    pub structures: FxHashMap<Name, StructInfo>,
    pub projections: FxHashMap<Name, ProjInfo>,
    pub matchers: FxHashMap<Name, MatcherInfo>,
    pub aux_recursors: FxHashSet<Name>,
    /// `@[match_pattern]` definitions, which match reduction may unfold at any transparency.
    pub match_patterns: FxHashSet<Name>,
    pub no_confusion: FxHashSet<Name>,
    pub elab_as_elim: FxHashSet<Name>,
    pub elab_without_expected_type: FxHashSet<Name>,
    pub coes: FxHashMap<Name, CoeInfo>,
    pub coe_decls: FxHashSet<Name>,
    pub aliases: FxHashMap<Name, Vec<Name>>,
    pub protected: FxHashSet<Name>,
    pub namespaces: FxHashSet<Name>,
    pub structural_rec: FxHashMap<Name, u32>,
    /// `@[induction_eliminator]` and `@[cases_eliminator]` (Lean's `customEliminatorExt`): the
    /// eliminator by whether it is for `induction` and the head constants of the targets' types,
    /// later entries replacing earlier ones. Scoped entries are left out.
    pub custom_eliminators: FxHashMap<(bool, Vec<Name>), Name>,
    /// `@[ext]` theorems (Lean's `extExtension`), in import order.
    pub ext_theorems: Vec<ExtEntry>,
    /// `@[refl]` lemmas (Lean's `reflExt`) with the discrimination tree keys of their relation, in
    /// import order.
    pub refl_lemmas: Vec<(Name, Vec<crate::meta::discr::Key>)>,
    /// `@[congr]` theorems (Lean's `congrExtension`) by the function they are for, in the order
    /// simp tries them: higher priority first, among equal ones the later first.
    pub congr_thms: FxHashMap<Name, Vec<CongrThm>>,
    /// The discrimination tree keys of the simp theorems `simp [c]` (`simp [← c]` when the flag
    /// is set) makes of a theorem whose statement has `no_index` annotations, which the
    /// environment export drops; one per theorem in `preprocess` order.
    pub no_index_keys: FxHashMap<(Name, bool), Vec<Vec<crate::meta::discr::Key>>>,
    /// Theorems with Lean's `@[defeq]` tag (proved by `rfl`), which `dsimp` may use.
    pub defeq: FxHashSet<Name>,
    /// Mathlib's `@[eqns]` overrides: a declaration's equation theorems, which `getEqnsFor?`
    /// returns before Lean's own.
    pub eqns: FxHashMap<Name, Vec<Name>>,
    /// Definitions by well-founded recursion and by `partial_fixpoint`, `inductive_fixpoint` or
    /// `coinductive_fixpoint` (Lean's `WF` and `PartialFixpoint` `eqnInfoExt`).
    pub wf_rec: FxHashSet<Name>,
    pub partial_fixpoint: FxHashSet<Name>,
}

/// A user congruence theorem: its name, the positions of its hypotheses, its priority.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct CongrThm {
    pub name: Name,
    pub hyps: Vec<u32>,
    pub prio: u32,
}

#[derive(serde::Serialize, serde::Deserialize)]
/// An `@[ext]` theorem with its priority and the discrimination tree keys of the type it is about.
pub struct ExtEntry {
    pub name: Name,
    pub prio: u32,
    pub keys: Vec<crate::meta::discr::Key>,
}

pub fn name(names: &mut Names, v: &Value) -> Name {
    let mut n = Name::ANON;
    for c in v.as_array().expect("name") {
        n = match c {
            Value::String(s) => names.str(n, s),
            c => names.num(n, c.as_u64().expect("name component")),
        };
    }
    n
}

fn opt_name(names: &mut Names, v: &Value) -> Option<Name> {
    if v.is_null() { None } else { Some(name(names, v)) }
}

fn u(v: &Value) -> u32 {
    v.as_u64().expect("integer") as u32
}

impl Info {
    /// Write the data to `elab.bin` and `simp.bin` in `dir`, after the stamp of the snapshot whose name table
    /// holds its names and the fingerprint of the types it is written as.
    pub fn save(&self, dir: &std::path::Path, stamp: u64) -> std::io::Result<()> {
        SimpSets::save(&self.simp_data, &dir.join("simp.bin"), stamp)?;
        let mut w = std::io::BufWriter::new(std::fs::File::create(dir.join("elab.bin"))?);
        std::io::Write::write_all(&mut w, &stamp.to_le_bytes())?;
        std::io::Write::write_all(&mut w, &SCHEMA.to_le_bytes())?;
        bincode::serialize_into(&mut w, self).map_err(std::io::Error::other)?;
        std::io::Write::flush(&mut w)
    }
    /// The data `save` wrote to `dir`, for the snapshot with `stamp`.
    pub fn read(dir: &std::path::Path, stamp: u64) -> Info {
        let path = &dir.join("elab.bin");
        let data = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let saved = u64::from_le_bytes(data[..8].try_into().expect("elaboration data stamp"));
        assert_eq!(saved, stamp, "{} was built against another name table; rebuild the snapshot with build-env", path.display());
        let schema = u64::from_le_bytes(data[8..16].try_into().expect("elaboration data schema"));
        assert_eq!(schema, SCHEMA, "{} was written by an elaborator with other data types; rebuild it with build-meta", path.display());
        let mut info: Info = bincode::deserialize(&data[16..]).expect("elaboration data");
        info.simp_sets = SimpSets::map(&dir.join("simp.bin"), stamp);
        info
    }
    /// The data `TermElab.lean meta` wrote to `dir`: `head.jsonl`, `i.jsonl` for each module in import order
    /// (`modules.txt`), then `tail.jsonl`.
    pub fn load(names: &mut Names, dir: &std::path::Path) -> Info {
        let modules = std::fs::read_to_string(dir.join("modules.txt")).expect("modules.txt").lines().count();
        let files = std::iter::once("head.jsonl".to_string()).chain((0..modules).map(|i| format!("{i}.jsonl"))).chain(["tail.jsonl".to_string()]);
        let mut info = Info::default();
        for f in files {
            let input = std::io::BufReader::new(std::fs::File::open(dir.join(&f)).unwrap_or_else(|e| panic!("{f}: {e}")));
            for line in input.lines() {
                let line = line.expect("read meta");
                if line.is_empty() {
                    continue;
                }
                let v: Value = serde_json::from_str(&line).expect("meta line");
                info.record(names, &v);
            }
        }
        for (i, e) in info.instances.iter().enumerate() {
            info.inst_index.insert(e.name, i as u32);
        }
        info.build_instance_trie();
        info
    }
    /// The instance index from the exported keys. Re-registered instances keep their first slot with the last
    /// priority.
    fn build_instance_trie(&mut self) {
        let mut first: FxHashMap<Name, u32> = FxHashMap::default();
        for (i, e) in self.instances.iter().enumerate() {
            first.entry(e.name).or_insert(i as u32);
        }
        let mut last_prio: FxHashMap<Name, u32> = FxHashMap::default();
        for e in &self.instances {
            last_prio.insert(e.name, e.prio);
        }
        for (i, ks) in std::mem::take(&mut self.inst_keys).iter().enumerate() {
            let e = &self.instances[i];
            if first[&e.name] != i as u32 {
                continue;
            }
            self.inst_trie.insert(ks, i as u32);
        }
        for e in self.instances.iter_mut() {
            e.prio = last_prio[&e.name];
        }
    }
    fn record(&mut self, names: &mut Names, v: &Value) {
        let o = v.as_object().unwrap();
        let (k, x) = o.iter().next().unwrap();
        match k.as_str() {
            "reducibility" => {
                let r = match v["status"].as_str().unwrap() {
                    "reducible" => Red::Reducible,
                    "irreducible" => Red::Irreducible,
                    "implicitReducible" => Red::ImplicitReducible,
                    "instanceReducible" => Red::InstanceReducible,
                    _ => Red::Semireducible,
                };
                // Only global reducibility; scoped entries are rare.
                if v.get("scope").is_none_or(|s| s.is_null()) {
                    self.red.insert(name(names, x), r);
                }
            }
            "simp" => {
                let set = name(names, x);
                let scope = opt_name(names, &v["scope"]);
                if let Some(t) = v.get("thm") {
                    if t.is_null() || v["proof"].is_null() {
                        return;
                    }
                    let thm = SimpThm {
                        origin: name(names, t),
                        inv: v["inv"].as_bool().unwrap(),
                        proof: name(names, &v["proof"]),
                        prio: u(&v["priority"]),
                        post: v["post"].as_bool().unwrap(),
                        perm: v["perm"].as_bool().unwrap(),
                        rfl: v["rfl"].as_bool().unwrap(),
                        scope,
                        keys: v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect(),
                    };
                    let keys = thm.keys.clone();
                    let s = self.simp_data.entry(set).or_default();
                    let i = s.thms.len() as u32;
                    if thm.post { s.post.insert(&keys, i) } else { s.pre.insert(&keys, i) }
                    s.thms.push(thm);
                } else if let Some(n) = v.get("unfold") {
                    let n = name(names, n);
                    self.simp_data.entry(set).or_default().unfold.push((n, scope));
                } else if let Some(n) = v.get("unfoldThms") {
                    let n = name(names, n);
                    let thms = v["thms"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                    self.simp_data.entry(set).or_default().unfold_thms.insert(n, thms);
                }
            }
            "simproc" => {
                self.simprocs.push(SimprocEntry {
                    name: name(names, x),
                    set: name(names, &v["set"]),
                    post: v["post"].as_bool().unwrap(),
                    keys: v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect(),
                    scope: opt_name(names, &v["scope"]),
                });
            }
            "instance" => {
                let e = InstEntry {
                    name: name(names, x),
                    class: name(names, &v["class"]),
                    prio: u(&v["priority"]),
                    synth_order: std::rc::Rc::new(v["synthOrder"].as_array().unwrap().iter().map(u).collect()),
                    scope: opt_name(names, &v["scope"]),
                };
                let keys = v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect();
                self.instances.push(e);
                self.inst_keys.push(keys);
            }
            "defaultInstance" => {
                let c = name(names, &v["class"]);
                let n = name(names, x);
                self.default_instances.entry(c).or_default().push((n, u(&v["priority"])));
            }
            "class" => {
                let c = ClassInfo { out_params: v["outParams"].as_array().unwrap().iter().map(u).collect() };
                self.classes.insert(name(names, x), c);
            }
            "structure" => {
                let field_names = v["fieldNames"].as_array().unwrap().iter().map(|f| name(names, f)).collect();
                let fields = v["fields"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|f| FieldInfo {
                        name: name(names, &f["name"]),
                        proj_fn: name(names, &f["projFn"]),
                        subobject: opt_name(names, &f["subobject"]),
                        bi: match f["binderInfo"].as_str().unwrap() {
                            "implicit" => BI::Implicit,
                            "strictImplicit" => BI::StrictImplicit,
                            "instImplicit" => BI::Inst,
                            _ => BI::Default,
                        },
                        default: opt_name(names, &f["default"]),
                        inherited_default: f.get("inheritedDefault").and_then(|d| opt_name(names, d)),
                    })
                    .collect();
                let parents = v["parents"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|p| ParentInfo {
                        struct_name: name(names, &p["structName"]),
                        subobject: p["subobject"].as_bool().unwrap(),
                        proj_fn: name(names, &p["projFn"]),
                    })
                    .collect();
                let resolution_order = v
                    .get("resolutionOrder")
                    .and_then(|r| r.as_array())
                    .map(|r| r.iter().map(|n| name(names, n)).collect())
                    .unwrap_or_default();
                self.structures.insert(name(names, x), StructInfo { field_names, fields, parents, resolution_order });
            }
            "projection" => {
                let p = ProjInfo {
                    ctor: name(names, &v["ctor"]),
                    nparams: u(&v["nparams"]),
                    i: u(&v["i"]),
                    from_class: v["fromClass"].as_bool().unwrap(),
                };
                self.projections.insert(name(names, x), p);
            }
            "matcher" => {
                let m = MatcherInfo {
                    num_params: u(&v["numParams"]),
                    num_discrs: u(&v["numDiscrs"]),
                    alt_num_params: v["altNumParams"].as_array().unwrap().iter().map(u).collect(),
                    uelim_pos: v["uElimPos"].as_u64().map(|k| k as u32),
                };
                self.matchers.insert(name(names, x), m);
            }
            "customEliminator" => {
                if v["scope"].is_null() {
                    let types = v["typeNames"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                    self.custom_eliminators.insert((v["induction"].as_bool().unwrap(), types), name(names, x));
                }
            }
            "ext" => {
                if v["scope"].is_null() {
                    let keys = v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect();
                    self.ext_theorems.push(ExtEntry { name: name(names, x), prio: u(&v["priority"]), keys });
                }
            }
            "congr" => {
                if v["scope"].is_null() {
                    let c = CongrThm { name: name(names, x), hyps: v["hyps"].as_array().unwrap().iter().map(u).collect(), prio: u(&v["priority"]) };
                    // `addSimpCongrTheoremEntry`'s insertion: before the first of no higher priority.
                    let es = self.congr_thms.entry(name(names, &v["fun"])).or_default();
                    let at = es.iter().position(|e| c.prio >= e.prio).unwrap_or(es.len());
                    es.insert(at, c);
                }
            }
            "refl" => {
                if v["scope"].is_null() {
                    let keys = v["keys"].as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect();
                    self.refl_lemmas.push((name(names, x), keys));
                }
            }
            "eqns" => {
                let thms = v["thms"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                self.eqns.insert(name(names, x), thms);
            }
            "wfRec" => {
                self.wf_rec.insert(name(names, x));
            }
            "partialFixpoint" => {
                self.partial_fixpoint.insert(name(names, x));
            }
            "defeq" => {
                self.defeq.insert(name(names, x));
            }
            "noIndex" => {
                let keys = v["keys"].as_array().unwrap().iter().map(|ks| ks.as_array().unwrap().iter().map(|k| crate::meta::discr::parse_key(names, &mut self.big_lits, k.as_str().unwrap())).collect()).collect();
                self.no_index_keys.insert((name(names, x), v["inv"].as_bool().unwrap()), keys);
            }
            "matchPattern" => {
                self.match_patterns.insert(name(names, x));
            }
            "auxRecursor" => {
                self.aux_recursors.insert(name(names, x));
            }
            "noConfusion" => {
                self.no_confusion.insert(name(names, x));
            }
            "elabAsElim" => {
                self.elab_as_elim.insert(name(names, x));
            }
            "elabWithoutExpectedType" => {
                self.elab_without_expected_type.insert(name(names, x));
            }
            "coe" => {
                let c = CoeInfo {
                    kind: match v["type"].as_str().unwrap() {
                        "coeFun" => CoeKind::CoeFun,
                        "coeSort" => CoeKind::CoeSort,
                        _ => CoeKind::Coe,
                    },
                    num_args: u(&v["numArgs"]),
                    coercee: u(&v["coercee"]),
                };
                self.coes.insert(name(names, x), c);
            }
            "coeDecl" => {
                self.coe_decls.insert(name(names, x));
            }
            "alias" => {
                let ts = v["targets"].as_array().unwrap().iter().map(|t| name(names, t)).collect();
                self.aliases.insert(name(names, x), ts);
            }
            "protected" => {
                self.protected.insert(name(names, x));
            }
            "namespace" => {
                self.namespaces.insert(name(names, x));
            }
            "structuralRec" => {
                self.structural_rec.insert(name(names, x), u(&v["recArgPos"]));
            }
            _ => {}
        }
    }
    pub fn red(&self, n: Name) -> Red {
        self.red.get(&n).copied().unwrap_or(Red::Semireducible)
    }
    pub fn is_class(&self, n: Name) -> bool {
        self.classes.contains_key(&n)
    }
}
