//! Module interface digests matching Lean 4.36 / Lake 5.0's `module` visibility levels:
//! - `pub_hash`: public interface (exported constants with `Exported::Axiom` proofs/bodies erased and `Exported::Absent`
//!   declarations omitted, public elaboration records without `DeclRanges`, exported `.olean` extension entries, public
//!   parser entries, and public recursion/visibility metadata).
//! - `meta_hash`: `pub_hash` plus `Section::Ir` (for `meta import` consumers).
//! - `all_hash`: full module content across all sections (for `import all` and non-`module` consumers).
//!
//! Transitive digests (`TransDigests`) and per-module `import_trace` follow `Lake/Build/Module.lean`'s
//! `ModuleImportInfo.addImport` and `elab/src/modules.rs`'s `effective_imports`.
#![forbid(unsafe_code)]

use crate::artifact::{DirectImport, Hash, Header};
use crate::env::{Const, Env, Store};
use crate::modules::Exported;
use crate::name::{Name, Names};
use crate::parse::state::{Entry as ParseEntry, Module as ParseModule};
use crate::record::Record;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// A module's own interface digests at Lake's three visibility levels (independent of its import manifest hashes),
/// plus `kernel_pub_hash` covering every non-proof kernel semantics reachable from exported declarations so a
/// downstream `module` build without `import all` can soundly reuse an earlier kernel-equivalent baseline artifact
/// without repacking intermediate modules.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct SelfDigests {
    pub(crate) pub_hash: Hash,
    pub(crate) meta_hash: Hash,
    pub(crate) all_hash: Hash,
    pub(crate) kernel_pub_hash: Hash,
}

impl SelfDigests {
    /// Fallback for legacy or prebuilt artifacts without recorded interface digests: treats all levels as the
    /// artifact's full hash so no false cache hit or baseline reuse is possible.
    pub(crate) fn opaque(hash: Hash) -> Self {
        Self { pub_hash: hash, meta_hash: hash, all_hash: hash, kernel_pub_hash: hash }
    }
}

impl Serialize for SelfDigests {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if s.is_human_readable() {
            let arr = [
                crate::artifact::hex(&self.pub_hash),
                crate::artifact::hex(&self.meta_hash),
                crate::artifact::hex(&self.all_hash),
                crate::artifact::hex(&self.kernel_pub_hash),
            ];
            arr.as_slice().serialize(s)
        } else {
            [self.pub_hash, self.meta_hash, self.all_hash, self.kernel_pub_hash].serialize(s)
        }
    }
}

impl<'de> Deserialize<'de> for SelfDigests {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        if !d.is_human_readable() {
            let [pub_hash, meta_hash, all_hash, kernel_pub_hash]: [Hash; 4] = Deserialize::deserialize(d)?;
            return Ok(Self { pub_hash, meta_hash, all_hash, kernel_pub_hash });
        }
        let arr: Vec<String> = Deserialize::deserialize(d)?;
        let parse = |s: &str| crate::artifact::of_hex(s).map_err(serde::de::Error::custom);
        match arr.as_slice() {
            [p, m, a] => {
                let all_hash = parse(a)?;
                Ok(Self { pub_hash: parse(p)?, meta_hash: parse(m)?, all_hash, kernel_pub_hash: all_hash })
            }
            [p, m, a, k] => Ok(Self {
                pub_hash: parse(p)?,
                meta_hash: parse(m)?,
                all_hash: parse(a)?,
                kernel_pub_hash: parse(k)?,
            }),
            _ => Err(serde::de::Error::custom(format!("expected 3 or 4 self digest hashes, got {}", arr.len()))),
        }
    }
}

/// Transitive import-closure digests carried forward from a module to its importers, matching `Lake/Build/Module.lean`'s
/// `transTrace`, `metaTransTrace`, `allTransTrace`, and `legacyTransTrace`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TransDigests {
    pub(crate) pub_hash: Hash,
    pub(crate) meta_hash: Hash,
    pub(crate) all_hash: Hash,
    pub(crate) legacy_hash: Hash,
}

/// Combined self and transitive digests of a module in topological order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ModuleDigests {
    pub(crate) self_d: SelfDigests,
    pub(crate) trans_d: TransDigests,
}

/// Imported edge flags relevant to interface propagation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ImportEdge<'a> {
    pub(crate) module: &'a str,
    pub(crate) public: bool,
    pub(crate) all: bool,
    pub(crate) meta: bool,
}

fn feed_edge(h: &mut blake3::Hasher, name: &str, trans: &Hash, own: &Hash) {
    h.update(&(name.len() as u64).to_le_bytes());
    h.update(name.as_bytes());
    h.update(trans);
    h.update(own);
}

/// Compute a module's `import_trace` (the interface-level cache key input for its direct imports) and its
/// [`TransDigests`] for downstream importers, following `Lake/Build/Module.lean`'s `ModuleImportInfo.addImport`.
pub(crate) fn compute_import_and_trans<'a>(
    is_module: bool,
    direct: impl IntoIterator<Item = (ImportEdge<'a>, ModuleDigests)>,
) -> (Hash, TransDigests) {
    let mut import_trace = blake3::Hasher::new_derive_key("leap interface import trace v1");
    import_trace.update(&[u8::from(is_module)]);
    let mut trans_pub = blake3::Hasher::new_derive_key("leap interface trans pub v1");
    let mut trans_meta = blake3::Hasher::new_derive_key("leap interface trans meta v1");
    let mut trans_all = blake3::Hasher::new_derive_key("leap interface trans all v1");
    let mut trans_legacy = blake3::Hasher::new_derive_key("leap interface trans legacy v1");

    for (imp, d) in direct {
        if !is_module {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.legacy_hash, &d.self_d.all_hash);
        } else if imp.all {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.all_hash, &d.self_d.all_hash);
        } else if imp.meta {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);
        } else {
            feed_edge(&mut import_trace, imp.module, &d.trans_d.pub_hash, &d.self_d.pub_hash);
        }

        feed_edge(&mut trans_legacy, imp.module, &d.trans_d.legacy_hash, &d.self_d.all_hash);

        if imp.all {
            feed_edge(&mut trans_all, imp.module, &d.trans_d.all_hash, &d.self_d.all_hash);
        } else if imp.meta {
            feed_edge(&mut trans_all, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);
        } else {
            feed_edge(&mut trans_all, imp.module, &d.trans_d.pub_hash, &d.self_d.pub_hash);
        }

        feed_edge(&mut trans_meta, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);

        if imp.public {
            if imp.meta {
                feed_edge(&mut trans_pub, imp.module, &d.trans_d.meta_hash, &d.self_d.meta_hash);
            } else {
                feed_edge(&mut trans_pub, imp.module, &d.trans_d.pub_hash, &d.self_d.pub_hash);
            }
        }
    }

    (
        *import_trace.finalize().as_bytes(),
        TransDigests {
            pub_hash: *trans_pub.finalize().as_bytes(),
            meta_hash: *trans_meta.finalize().as_bytes(),
            all_hash: *trans_all.finalize().as_bytes(),
            legacy_hash: *trans_legacy.finalize().as_bytes(),
        },
    )
}

/// Compute [`ModuleDigests`] for every module of a [`crate::build::deps::DependencySet`] in topological order.
/// Dependency-set modules without stored `self_digests` safely fall back to their full artifact hashes.
pub(crate) fn dep_set_digests(set: &crate::build::deps::DependencySet) -> Vec<ModuleDigests> {
    let ws_self: FxHashMap<String, SelfDigests> = crate::build::deps::WsSetMeta::read(&set.dir)
        .map(|meta| {
            meta.modules
                .into_iter()
                .filter_map(|m| m.self_digests.map(|d| (m.name, d)))
                .collect()
        })
        .unwrap_or_default();
    let mut by_name: FxHashMap<&str, ModuleDigests> = FxHashMap::with_capacity_and_hasher(set.modules.len(), Default::default());
    let mut out = Vec::with_capacity(set.modules.len());
    for m in &set.modules {
        let self_d = ws_self
            .get(&m.header.module)
            .copied()
            .unwrap_or_else(|| SelfDigests::opaque(m.hash));
        // Dependency sets are immutable during a workspace build; whether a set module is `module` or legacy does not
        // matter when `self_d` is opaque, and its direct imports' `public`/`all`/`meta` flags are in `m.header.direct`.
        let (_, trans_d) = compute_import_and_trans(
            true,
            m.header.direct.iter().map(|d| {
                let dep = by_name.get(d.module.as_str()).copied().unwrap_or(ModuleDigests {
                    self_d: SelfDigests::opaque([0; 32]),
                    trans_d: TransDigests { pub_hash: [0; 32], meta_hash: [0; 32], all_hash: [0; 32], legacy_hash: [0; 32] },
                });
                (ImportEdge { module: &d.module, public: d.public, all: d.all, meta: d.meta }, dep)
            }),
        );
        let md = ModuleDigests { self_d, trans_d };
        by_name.insert(&m.header.module, md);
        out.push(md);
    }
    out
}

/// Canonical hash of an empty exported-entries array (shared by `None` and `Some([])` cold entries so adding
/// private-only cold entries like `declarationRangesExt` leaves `pub_hash` unchanged).
pub(crate) fn empty_exported_entries_hash() -> Hash {
    *blake3::hash(b"leap interface exported entries empty v1").as_bytes()
}

fn hash_header(h: &mut blake3::Hasher, header: &Header, include_origin: bool) {
    h.update(&(header.module.len() as u64).to_le_bytes());
    h.update(header.module.as_bytes());
    if include_origin {
        h.update(&[header.origin as u8]);
    }
    h.update(&header.base);
    h.update(&(header.direct.len() as u64).to_le_bytes());
    for d in &header.direct {
        h.update(&[u8::from(d.public) | (u8::from(d.all) << 1) | (u8::from(d.meta) << 2)]);
        h.update(&(d.module.len() as u64).to_le_bytes());
        h.update(d.module.as_bytes());
    }
}

fn hash_str_slice(h: &mut blake3::Hasher, items: &[String]) {
    h.update(&(items.len() as u64).to_le_bytes());
    for s in items {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
}

/// Whether `rec` is invisible to a `module` importer without `import all`.
/// `DeclRanges` lives in `.olean.server` only; `ExtraModUse { exported: false, .. }` is private; records keyed by a
/// private name that is NOT exported (`private_in_public`) are hidden by `Modules::sees_entry`.
fn record_is_private_only(names: &Names, rec: &Record, exported_names: &FxHashSet<Name>) -> bool {
    let priv_unexported = |n: Name| names.is_private(n) && !exported_names.contains(&n);
    match rec {
        Record::DeclRanges { .. } => true,
        Record::ExtraModUse { exported: false, .. } => true,
        Record::ExtraModUse { exported: true, .. } => false,
        Record::Tag(_, n)
        | Record::Reducibility { name: n, .. }
        | Record::SimpUnfold { unfold: n, .. }
        | Record::SimpUnfoldThms { unfold: n, .. }
        | Record::Simproc { name: n, .. }
        | Record::Instance { name: n, .. }
        | Record::DefaultInstance { name: n, .. }
        | Record::Class { name: n, .. }
        | Record::Structure { name: n, .. }
        | Record::AuxParentProjection { name: n, .. }
        | Record::Projection { name: n, .. }
        | Record::NoConfusion { name: n, .. }
        | Record::SparseCasesOn { name: n, .. }
        | Record::Matcher { name: n, .. }
        | Record::CongrKinds { name: n, .. }
        | Record::Congr { name: n, .. }
        | Record::FunIndInfo { name: n, .. }
        | Record::StructuralRec { name: n, .. }
        | Record::Ext { name: n, .. }
        | Record::Refl { name: n, .. }
        | Record::PartialFixpointMonotone { name: n, .. }
        | Record::NoIndex { name: n, .. }
        | Record::Coe { name: n, .. }
        | Record::CustomEliminator { name: n, .. }
        | Record::UnificationHint { name: n, .. }
        | Record::Macro { decl: n, .. }
        | Record::TermElab { decl: n, .. }
        | Record::Alias { target: n, .. }
        | Record::IndirectModUse { name: n, .. }
        | Record::Eqns { name: n, .. }
        | Record::DeprecatedArg { name: n, .. }
        | Record::GrindSymbolPrio { name: n, .. }
        | Record::GrindEmatch { thm: n, .. }
        | Record::GrindExt { ext: n, .. }
        | Record::GrindCases { cases: n, .. }
        | Record::GrindInj { inj: n, .. }
        | Record::GrindFunCC { fun_cc: n, .. } => priv_unexported(*n),
        Record::SimpThm { thm, .. } => thm.is_some_and(priv_unexported),
    }
}

fn parse_entry_is_private_only(names: &Names, entry: &ParseEntry, exported_names: &FxHashSet<Name>) -> bool {
    let priv_unexported = |n: Name| names.is_private(n) && !exported_names.contains(&n);
    match entry {
        ParseEntry::Token(_) => false,
        ParseEntry::Kind(n) => priv_unexported(*n),
        ParseEntry::Category { decl, .. } | ParseEntry::Parser { decl, .. } => priv_unexported(*decl),
    }
}

/// Inputs from a freshly elaborated or stood-in module needed to compute [`SelfDigests`].
pub(crate) struct DigestInputs<'a> {
    pub(crate) header: &'a Header,
    pub(crate) st: &'a Store,
    pub(crate) env: &'a Env,
    pub(crate) consts: &'a [&'a Const],
    pub(crate) records: &'a [Record],
    pub(crate) parser: &'a ParseModule,
    pub(crate) visibility: &'a serde_json::Value,
    pub(crate) recursion: &'a serde_json::Value,
    pub(crate) partial_axioms: &'a [serde_json::Value],
    pub(crate) constants_bytes: &'a [u8],
    pub(crate) records_bytes: &'a [u8],
    pub(crate) module_data_bytes: &'a [u8],
    pub(crate) regions: Option<&'a crate::elab::lean_meta::ExportedRegions>,
}

/// Compute `(pub_hash, meta_hash, all_hash)` for a module.
pub(crate) fn compute_self_digests(input: &DigestInputs<'_>) -> SelfDigests {
    let mut all = blake3::Hasher::new_derive_key("leap interface self all v1");
    hash_header(&mut all, input.header, true);
    all.update(blake3::hash(input.constants_bytes).as_bytes());
    all.update(blake3::hash(input.records_bytes).as_bytes());
    all.update(blake3::hash(input.module_data_bytes).as_bytes());
    if let Some(r) = input.regions {
        all.update(&[1]);
        all.update(blake3::hash(&r.entries.bytes).as_bytes());
        match &r.cold_entries {
            Some(c) => {
                all.update(&[1]);
                all.update(blake3::hash(&c.bytes).as_bytes());
            }
            None => {
                all.update(&[0]);
            }
        }
        all.update(blake3::hash(&r.ir.bytes).as_bytes());
    } else {
        all.update(&[0]);
    }
    let all_hash = *all.finalize().as_bytes();

    let is_module = input.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
    let has_unknown = input.visibility.get("unknown").and_then(|v| v.as_array()).is_some_and(|a| !a.is_empty());
    if !is_module || has_unknown {
        return SelfDigests { pub_hash: all_hash, meta_hash: all_hash, all_hash, kernel_pub_hash: all_hash };
    }

    // Classify every constant's export form from `visibility`.
    let mut forms: FxHashMap<String, Exported> = FxHashMap::default();
    for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
        for n in input.visibility[key].as_array().into_iter().flatten() {
            forms.insert(n.to_string(), form);
        }
    }

    let mut public_consts: Vec<Const> = Vec::with_capacity(input.consts.len());
    let mut exported_names: FxHashSet<Name> = FxHashSet::default();
    let mut as_is_names: FxHashSet<Name> = FxHashSet::default();
    let mut public_axioms: Vec<String> = Vec::new();
    for &c in input.consts {
        let key = crate::record::name_json(&input.st.names, c.name).to_string();
        let form = forms.get(&key).copied().unwrap_or(Exported::AsIs);
        match form {
            Exported::Absent => {}
            Exported::Axiom => {
                exported_names.insert(c.name);
                public_axioms.push(key);
                public_consts.push(c.exported_axiom());
            }
            Exported::AsIs => {
                exported_names.insert(c.name);
                as_is_names.insert(c.name);
                public_consts.push(c.clone());
            }
        }
    }

    let public_const_refs: Vec<&Const> = public_consts.iter().collect();
    let public_const_bytes = super::const_section::write_with_eqns(
        input.st,
        &public_const_refs,
        input.env,
        |n| as_is_names.contains(&n),
    );

    let public_records: Vec<Record> = input
        .records
        .iter()
        .filter(|r| !record_is_private_only(&input.st.names, r, &exported_names))
        .cloned()
        .collect();
    let public_records_bytes = crate::record_bin::encode(&input.st.names, &public_records);

    let public_parser = ParseModule {
        imports: input.parser.imports.clone(),
        entries: input
            .parser
            .entries
            .iter()
            .filter(|(_, e)| !parse_entry_is_private_only(&input.st.names, e, &exported_names))
            .cloned()
            .collect(),
    };
    let public_parser_json = super::equiv::parser_entries(&input.st.names, &public_parser);
    let public_parser_bytes = serde_json::to_vec(&public_parser_json).expect("public parser json");

    let as_is_json: FxHashSet<String> = as_is_names
        .iter()
        .map(|&n| crate::record::name_json(&input.st.names, n).to_string())
        .collect();
    let public_recursion: Vec<&serde_json::Value> = input
        .recursion
        .as_array()
        .into_iter()
        .flatten()
        .filter(|clique| {
            clique
                .get("structural")
                .or_else(|| clique.get("wf"))
                .and_then(|v| v.as_array())
                .is_some_and(|names| names.iter().any(|n| as_is_json.contains(&n.to_string())))
        })
        .collect();
    let public_recursion_bytes = serde_json::to_vec(&public_recursion).expect("public recursion json");
    let partial_axioms_bytes = serde_json::to_vec(input.partial_axioms).expect("partial axioms json");

    let mut pub_h = blake3::Hasher::new_derive_key("leap interface self pub v1");
    hash_header(&mut pub_h, input.header, false);
    pub_h.update(blake3::hash(&public_const_bytes).as_bytes());
    pub_h.update(blake3::hash(&public_records_bytes).as_bytes());
    pub_h.update(blake3::hash(&public_parser_bytes).as_bytes());
    pub_h.update(blake3::hash(&public_recursion_bytes).as_bytes());
    pub_h.update(blake3::hash(&partial_axioms_bytes).as_bytes());
    hash_str_slice(&mut pub_h, &public_axioms);
    if let Some(r) = input.regions {
        pub_h.update(&[1]);
        pub_h.update(&r.exported_entries_hash);
        pub_h.update(&r.exported_cold_entries_hash);
    } else {
        pub_h.update(&[0]);
    }
    let pub_hash = *pub_h.finalize().as_bytes();

    let mut meta_h = blake3::Hasher::new_derive_key("leap interface self meta v1");
    meta_h.update(&pub_hash);
    if let Some(r) = input.regions {
        meta_h.update(&[1]);
        meta_h.update(blake3::hash(&r.ir.bytes).as_bytes());
        hash_str_slice(&mut meta_h, &r.ir_exts);
        hash_str_slice(&mut meta_h, &r.ir_decls);
    } else {
        meta_h.update(&[0]);
    }
    let meta_hash = *meta_h.finalize().as_bytes();
    let kernel_pub_hash = compute_kernel_pub_hash(input, &pub_hash, &exported_names);

    SelfDigests { pub_hash, meta_hash, all_hash, kernel_pub_hash }
}

fn collect_expr_consts(st: &Store, root: crate::expr::Expr, out: &mut FxHashSet<Name>) {
    use crate::expr::E;
    let mut stack = vec![root];
    let mut seen: FxHashSet<crate::expr::Expr> = FxHashSet::default();
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.get(e) {
            E::Const(n, _) => {
                out.insert(n);
            }
            E::Proj(s, _, y) => {
                out.insert(s);
                stack.push(y);
            }
            E::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                stack.push(t);
                stack.push(b);
            }
            E::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            E::MData(_, y) => stack.push(y),
            E::BVar(_) | E::FVar(_) | E::MVar(_) | E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) => {}
        }
    }
}

/// Compute `kernel_pub_hash`: commits to `pub_hash`, every non-theorem constant transitively reachable from any
/// exported declaration (preserving full bodies of non-exposed `public def`s and any private helpers they call), and
/// every reachable theorem's signature plus direct/local-transitive axiom/sorry footprint (while ignoring unreferenced
/// private theorems and axiom-preserving proof term edits).
fn compute_kernel_pub_hash(input: &DigestInputs<'_>, pub_hash: &Hash, exported_names: &FxHashSet<Name>) -> Hash {
    use crate::env::Kind;
    let local_by_name: FxHashMap<Name, &Const> = input.consts.iter().map(|&c| (c.name, c)).collect();

    // 1. Reachability closure of all constants reachable from exported declarations without unfolding theorem proofs.
    let mut kernel_needed: FxHashSet<Name> = FxHashSet::default();
    let mut queue: Vec<Name> = Vec::new();
    for &c in input.consts {
        if exported_names.contains(&c.name) && kernel_needed.insert(c.name) {
            queue.push(c.name);
        }
    }
    let mut refs = FxHashSet::default();
    while let Some(n) = queue.pop() {
        let Some(&c) = local_by_name.get(&n) else { continue };
        refs.clear();
        collect_expr_consts(input.st, c.ty, &mut refs);
        match &c.kind {
            Kind::Axiom | Kind::Quot(_) | Kind::Thm { .. } => {}
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => {
                collect_expr_consts(input.st, *value, &mut refs);
            }
            Kind::Induct { all, ctors, .. } => {
                for &x in all.iter().chain(ctors.iter()) {
                    refs.insert(x);
                }
            }
            Kind::Ctor { induct, .. } => {
                refs.insert(*induct);
            }
            Kind::Rec { all, rules, .. } => {
                for &x in all {
                    refs.insert(x);
                }
                for r in rules {
                    refs.insert(r.ctor);
                    collect_expr_consts(input.st, r.rhs, &mut refs);
                }
            }
        }
        for dep in refs.drain() {
            if local_by_name.contains_key(&dep) && kernel_needed.insert(dep) {
                queue.push(dep);
            }
        }
    }

    // 2. For every reachable theorem, collect its transitive axiom/sorry footprint (across local constants and direct
    //    references to axioms in `input.env`).
    let mut axiom_memo: FxHashMap<Name, Vec<String>> = FxHashMap::default();
    let mut thm_axioms: Vec<(String, Vec<String>)> = Vec::new();
    for &c in input.consts {
        if !kernel_needed.contains(&c.name) || !matches!(c.kind, Kind::Thm { .. }) {
            continue;
        }
        let mut seen_local: FxHashSet<Name> = FxHashSet::default();
        let mut work = vec![c.name];
        let mut found: FxHashSet<String> = FxHashSet::default();
        while let Some(cur) = work.pop() {
            if !seen_local.insert(cur) {
                continue;
            }
            if let Some(cached) = axiom_memo.get(&cur) {
                found.extend(cached.iter().cloned());
                continue;
            }
            if let Some(&lc) = local_by_name.get(&cur) {
                if matches!(lc.kind, Kind::Axiom) {
                    found.insert(crate::record::name_json(&input.st.names, cur).to_string());
                    continue;
                }
                refs.clear();
                collect_expr_consts(input.st, lc.ty, &mut refs);
                if let Some(val) = input.env.value(input.st, lc) {
                    collect_expr_consts(input.st, val, &mut refs);
                }
                for dep in refs.drain() {
                    if local_by_name.contains_key(&dep) {
                        work.push(dep);
                    } else if input.env.get(input.st, dep).is_some_and(|ec| matches!(ec.kind, Kind::Axiom))
                        || input.st.names.display(dep) == "sorryAx"
                    {
                        found.insert(crate::record::name_json(&input.st.names, dep).to_string());
                    }
                }
            }
        }
        let mut sorted: Vec<String> = found.into_iter().collect();
        sorted.sort();
        axiom_memo.insert(c.name, sorted.clone());
        thm_axioms.push((crate::record::name_json(&input.st.names, c.name).to_string(), sorted));
    }

    // 3. Serialize reachable constants (erasing theorem proofs only) and hash with `pub_hash` + theorem axiom sets.
    let mut kernel_consts: Vec<Const> = Vec::with_capacity(kernel_needed.len());
    for &c in input.consts {
        if !kernel_needed.contains(&c.name) {
            continue;
        }
        if matches!(c.kind, Kind::Thm { .. }) {
            kernel_consts.push(c.exported_axiom());
        } else {
            kernel_consts.push(c.clone());
        }
    }
    let kernel_refs: Vec<&Const> = kernel_consts.iter().collect();
    let kernel_const_bytes = super::const_section::write_with_eqns(
        input.st,
        &kernel_refs,
        input.env,
        |n| kernel_needed.contains(&n),
    );

    let mut h = blake3::Hasher::new_derive_key("leap interface self kernel pub v1");
    h.update(pub_hash);
    h.update(blake3::hash(&kernel_const_bytes).as_bytes());
    h.update(&(thm_axioms.len() as u64).to_le_bytes());
    for (name, axioms) in &thm_axioms {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        hash_str_slice(&mut h, axioms);
    }
    *h.finalize().as_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::artifact::Origin;
    use crate::env::{Block, Hints, Kind, LazyExpr};

    fn dummy_header(module: &str) -> Header {
        Header { module: module.into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() }
    }

    #[test]
    fn private_theorem_and_proof_edits_preserve_pub_and_meta_digests() {
        let mut st = Store::empty();
        let prop = st.prop();
        let nat = st.names.of("Nat");
        let nat_ty = st.cnst(nat, &[]);
        let pub_def = Const {
            name: st.names.of("M.f"),
            lparams: vec![],
            ty: nat_ty,
            kind: Kind::Def { value: st.nat_lit(1), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let pub_thm_v1 = Const {
            name: st.names.of("M.t"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(st.nat_lit(1)), all: Block::Alone },
            unsafe_: false,
        };
        let pub_thm_v2 = Const {
            name: st.names.of("M.t"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(st.nat_lit(2)), all: Block::Alone },
            unsafe_: false,
        };
        let p0 = st.names.of("_private");
        let p1 = st.names.str(p0, "M");
        let p2 = st.names.num(p1, 0);
        let p3 = st.names.str(p2, "M");
        let priv_name = st.names.str(p3, "helper");
        let priv_thm = Const {
            name: priv_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(prop), all: Block::Alone },
            unsafe_: false,
        };

        let env = Env::new(vec![]);
        let header = dummy_header("M");
        let parser = ParseModule::default();
        let rec_v1 = vec![Record::DeclRanges { name: pub_def.name, range: [1, 0, 0, 1, 10, 10], selection: [1, 0, 0, 1, 1, 1] }];
        let rec_v2 = vec![
            Record::DeclRanges { name: pub_def.name, range: [5, 0, 0, 5, 10, 10], selection: [5, 0, 0, 5, 1, 1] },
            Record::DeclRanges { name: priv_thm.name, range: [1, 0, 0, 1, 10, 10], selection: [1, 0, 0, 1, 1, 1] },
            Record::SimpThm {
                set: st.names.of("simp"),
                thm: Some(priv_thm.name),
                proof: Some(priv_thm.name),
                level_params: vec![],
                inv: false,
                keys: vec![],
                priority: 1000,
                post: true,
                perm: false,
                rfl: false,
                scope: None,
            },
        ];

        let vis_v1 = serde_json::json!({"module": true, "absent": [], "axioms": [["M", "t"]], "unknown": []});
        let vis_v2 = serde_json::json!({
            "module": true,
            "absent": [["_private", "M", 0, "M", "helper"]],
            "axioms": [["M", "t"]],
            "unknown": []
        });

        let c1 = [&pub_def, &pub_thm_v1];
        let c2 = [&pub_def, &pub_thm_v2, &priv_thm];
        let d1 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &c1, records: &rec_v1, parser: &parser,
            visibility: &vis_v1, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c1", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        let d2 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &c2, records: &rec_v2, parser: &parser,
            visibility: &vis_v2, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c2", records_bytes: b"r2", module_data_bytes: b"m2", regions: None,
        });

        assert_eq!(d1.pub_hash, d2.pub_hash, "private decl, theorem proof, and DeclRanges must not change pub_hash");
        assert_eq!(d1.meta_hash, d2.meta_hash, "private decl and theorem proof without IR change must not change meta_hash");
        assert_eq!(d1.kernel_pub_hash, d2.kernel_pub_hash, "private theorem and axiom-preserving proof edit must not change kernel_pub_hash");
        assert_ne!(d1.all_hash, d2.all_hash, "all_hash must change so import all / non-module rebuilds");

        // Changing a non-exposed public def body preserves pub_hash but MUST change kernel_pub_hash.
        let vis_nonexposed = serde_json::json!({
            "module": true,
            "absent": [],
            "axioms": [crate::record::name_json(&st.names, pub_def.name), crate::record::name_json(&st.names, pub_thm_v1.name)],
        });
        let pub_def_ne_v2 = Const {
            kind: Kind::Def { value: st.nat_lit(77), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            ..pub_def.clone()
        };
        let d_ne1 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&pub_def, &pub_thm_v1], records: &rec_v1, parser: &parser,
            visibility: &vis_nonexposed, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"ne1", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        let d_ne2 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&pub_def_ne_v2, &pub_thm_v1], records: &rec_v1, parser: &parser,
            visibility: &vis_nonexposed, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"ne2", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_eq!(d_ne1.pub_hash, d_ne2.pub_hash, "non-exposed public def body edit preserves pub_hash");
        assert_ne!(d_ne1.kernel_pub_hash, d_ne2.kernel_pub_hash, "non-exposed public def body edit must invalidate kernel_pub_hash");

        // Changing a public theorem's proof to depend on `sorryAx` preserves pub_hash but MUST change kernel_pub_hash.
        let sorry_name = st.names.of("sorryAx");
        let sorry_expr = st.cnst(sorry_name, &[]);
        let pub_thm_sorry = Const {
            kind: Kind::Thm { value: LazyExpr::ready(sorry_expr), all: Block::Alone },
            ..pub_thm_v1.clone()
        };
        let d_sorry = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&pub_def, &pub_thm_sorry], records: &rec_v1, parser: &parser,
            visibility: &vis_v1, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"sorry", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_eq!(d1.pub_hash, d_sorry.pub_hash, "theorem proof edit to sorry preserves pub_hash");
        assert_ne!(d1.kernel_pub_hash, d_sorry.kernel_pub_hash, "introducing sorryAx in a public theorem must invalidate kernel_pub_hash");

        // Changing a public def body MUST change pub_hash.
        let pub_def_v2 = Const {
            kind: Kind::Def { value: st.nat_lit(99), hints: Hints::Regular(1), all: Block::Alone, partial: false },
            ..pub_def.clone()
        };
        let c3 = [&pub_def_v2, &pub_thm_v1];
        let d3 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &c3, records: &rec_v1, parser: &parser,
            visibility: &vis_v1, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c3", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_ne!(d1.pub_hash, d3.pub_hash, "public def body edit must invalidate pub_hash");
    }

    #[test]
    fn non_module_private_edit_invalidates_pub_hash() {
        let mut st = Store::empty();
        let prop = st.prop();
        let priv_thm = Const {
            name: st.names.of("_private.Legacy.0.Legacy.h"),
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(prop), all: Block::Alone },
            unsafe_: false,
        };
        let env = Env::new(vec![]);
        let header = dummy_header("Legacy");
        let parser = ParseModule::default();
        let vis = serde_json::json!({"module": false});
        let d1 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[], records: &[], parser: &parser,
            visibility: &vis, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c1", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        let d2 = compute_self_digests(&DigestInputs {
            header: &header, st: &st, env: &env, consts: &[&priv_thm], records: &[], parser: &parser,
            visibility: &vis, recursion: &serde_json::json!([]), partial_axioms: &[],
            constants_bytes: b"c2", records_bytes: b"r1", module_data_bytes: b"m1", regions: None,
        });
        assert_ne!(d1.pub_hash, d2.pub_hash, "non-module edit must invalidate all digests");
    }

    #[test]
    fn import_trace_follows_lake_module_rules() {
        let a_v1 = ModuleDigests {
            self_d: SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [3; 32], kernel_pub_hash: [4; 32] },
            trans_d: TransDigests { pub_hash: [10; 32], meta_hash: [20; 32], all_hash: [30; 32], legacy_hash: [40; 32] },
        };
        let a_priv_edit = ModuleDigests {
            self_d: SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [99; 32], kernel_pub_hash: [4; 32] },
            trans_d: a_v1.trans_d,
        };
        let a_meta_edit = ModuleDigests {
            self_d: SelfDigests { pub_hash: [1; 32], meta_hash: [88; 32], all_hash: [99; 32], kernel_pub_hash: [4; 32] },
            trans_d: a_v1.trans_d,
        };

        let edge_pub = ImportEdge { module: "A", public: true, all: false, meta: false };
        let edge_meta = ImportEdge { module: "A", public: false, all: false, meta: true };
        let edge_all = ImportEdge { module: "A", public: false, all: true, meta: false };

        // Plain `import A` in a `module` file ignores both private edits and meta/IR edits.
        assert_eq!(compute_import_and_trans(true, [(edge_pub, a_v1)]).0, compute_import_and_trans(true, [(edge_pub, a_priv_edit)]).0);
        assert_eq!(compute_import_and_trans(true, [(edge_pub, a_v1)]).0, compute_import_and_trans(true, [(edge_pub, a_meta_edit)]).0);

        // `meta import A` ignores pure private edits without IR change, but invalidates on meta/IR edits.
        assert_eq!(compute_import_and_trans(true, [(edge_meta, a_v1)]).0, compute_import_and_trans(true, [(edge_meta, a_priv_edit)]).0);
        assert_ne!(compute_import_and_trans(true, [(edge_meta, a_v1)]).0, compute_import_and_trans(true, [(edge_meta, a_meta_edit)]).0);

        // `import all A` and non-`module` files invalidate on private edits.
        assert_ne!(compute_import_and_trans(true, [(edge_all, a_v1)]).0, compute_import_and_trans(true, [(edge_all, a_priv_edit)]).0);
        assert_ne!(compute_import_and_trans(false, [(edge_pub, a_v1)]).0, compute_import_and_trans(false, [(edge_pub, a_priv_edit)]).0);

        // Transitive: B does `public import A`, C does `import B` vs `import all B` vs non-`module`.
        let b_v1 = ModuleDigests {
            self_d: SelfDigests { pub_hash: [5; 32], meta_hash: [6; 32], all_hash: [7; 32], kernel_pub_hash: [8; 32] },
            trans_d: compute_import_and_trans(true, [(edge_pub, a_v1)]).1,
        };
        let b_after_priv = ModuleDigests {
            self_d: b_v1.self_d,
            trans_d: compute_import_and_trans(true, [(edge_pub, a_priv_edit)]).1,
        };
        let edge_b = ImportEdge { module: "B", public: true, all: false, meta: false };
        let edge_b_all = ImportEdge { module: "B", public: false, all: true, meta: false };
        assert_eq!(compute_import_and_trans(true, [(edge_b, b_v1)]).0, compute_import_and_trans(true, [(edge_b, b_after_priv)]).0);
        // `import all B` does NOT see A's private part unless B also did `import all A`.
        assert_eq!(compute_import_and_trans(true, [(edge_b_all, b_v1)]).0, compute_import_and_trans(true, [(edge_b_all, b_after_priv)]).0);
        // Non-`module` C importing B DOES see A's private part (legacyTransTrace).
        assert_ne!(compute_import_and_trans(false, [(edge_b, b_v1)]).0, compute_import_and_trans(false, [(edge_b, b_after_priv)]).0);
    }

    #[test]
    fn self_digests_roundtrip_json_and_bincode() {
        let d = SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [3; 32], kernel_pub_hash: [4; 32] };
        let json = serde_json::to_string(&d).unwrap();
        assert_eq!(serde_json::from_str::<SelfDigests>(&json).unwrap(), d);
        let legacy_json = serde_json::to_string(&[
            crate::artifact::hex(&d.pub_hash),
            crate::artifact::hex(&d.meta_hash),
            crate::artifact::hex(&d.all_hash),
        ]).unwrap();
        assert_eq!(
            serde_json::from_str::<SelfDigests>(&legacy_json).unwrap(),
            SelfDigests { pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [3; 32], kernel_pub_hash: [3; 32] }
        );
        let bin = bincode::serialize(&d).unwrap();
        assert_eq!(bincode::deserialize::<SelfDigests>(&bin).unwrap(), d);
    }
}
