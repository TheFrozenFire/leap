//! Public interface fingerprinting and early-cutoff artifact repacking for `module` files.
//!
//! A `module` file's public interface hash captures everything an importer without `import all`
//! can observe: exported constants (with `Exported::Absent` omitted and `Exported::Axiom` stripped
//! of values/proofs), exported `wf`/`structural` equation infos, elaboration records excluding
//! server-only `DeclRanges` and private non-meta `ExtraModUse`, exported `Section::Entries` and
//! `Section::ColdEntries` parts (`[0]`), `Section::Ir`, exported `ModuleData` fields, and `public`
//! or `meta` direct imports' effective hashes.
//!
//! Non-`module` files, stand-ins, and any artifact with unknown visibility fail closed to the full
//! artifact hash.
#![forbid(unsafe_code)]

use super::const_section::{ConstSection, DecodeMemo, MutStoreSink};
use super::module_data::ModuleData;
use crate::artifact::{Artifact, Hash, Header, ImportRef, Origin, Section};
use crate::env::{Const, Env, Kind, Store};
use crate::name::Names;
use crate::record::Record;
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::Path;

/// Compute the public interface hash of `artifact`.
///
/// `import_hash(module, require_full)` returns the effective hash of direct import `module`
/// (its full artifact hash when `require_full` is true, else its public interface hash).
/// Fails closed to `artifact.hash` for non-`module` files, stand-ins, unknown visibility, or
/// any section that cannot be decomposed cleanly.
pub(crate) fn public_interface_hash(
    artifact: &Artifact,
    import_hash: impl Fn(&str, bool) -> Option<Hash>,
) -> Hash {
    compute_public_interface_hash(artifact, import_hash).unwrap_or(artifact.hash)
}

fn compute_public_interface_hash(
    artifact: &Artifact,
    import_hash: impl Fn(&str, bool) -> Option<Hash>,
) -> Option<Hash> {
    if artifact.header.origin != Origin::Built {
        return None;
    }
    let module_bytes = artifact.section(Section::Module).ok()?;
    let output: ModuleData = crate::json::from_slice_deep(module_bytes).ok()?;
    if output.visibility["module"].as_bool() != Some(true) {
        return None;
    }
    if output.visibility["unknown"].as_array().is_some_and(|u| !u.is_empty()) {
        return None;
    }

    let mut absent_names: FxHashSet<String> = FxHashSet::default();
    for n in output.visibility["absent"].as_array().into_iter().flatten() {
        absent_names.insert(canonical_json(n));
    }
    let mut axiom_names: FxHashSet<String> = FxHashSet::default();
    for n in output.visibility["axioms"].as_array().into_iter().flatten() {
        axiom_names.insert(canonical_json(n));
    }

    let mut h = blake3::Hasher::new_derive_key("leap public interface v2");
    hash_str(&mut h, &artifact.header.module);
    h.update(&artifact.header.base);
    h.update(&[artifact.header.origin as u8]);

    // Public and meta direct imports affect what an importer transitively observes or executes.
    // A `meta` import (including `public meta import`) brings transitive comptime IR through private
    // edges, so it must commit to the imported module's full artifact hash.
    let visible_imports: Vec<_> = artifact
        .header
        .direct
        .iter()
        .filter(|d| d.public || d.meta)
        .collect();
    h.update(&(visible_imports.len() as u64).to_le_bytes());
    for d in visible_imports {
        hash_str(&mut h, &d.module);
        h.update(&[u8::from(d.public) | (u8::from(d.all) << 1) | (u8::from(d.meta) << 2)]);
        let require_full = d.all || d.meta || !d.public;
        let dep = import_hash(&d.module, require_full)?;
        h.update(&dep);
    }

    // Exported constants (Absent omitted, Axiom stripped of value/proof, AsIs full), plus wf/structural.
    let const_bytes = artifact.section(Section::Constants).ok()?;
    let sec = ConstSection::parse(const_bytes).ok()?;
    let mut st = Store::empty();
    let mut env = Env::new(Vec::new());
    let mut memo = DecodeMemo::default();
    let empty_renames = FxHashMap::default();
    let mut exported_consts: Vec<Const> = Vec::new();
    let mut exported_name_set: FxHashSet<crate::name::Name> = FxHashSet::default();
    let mut kind_tags: Vec<(u8, bool)> = Vec::new();
    {
        let mut sink = MutStoreSink { st: &mut st, persist: false, renamed: &empty_renames };
        for i in 0..sec.const_count() {
            let (name_id, _) = sec.const_name_and_lparams(i);
            let name = sec.decode_name(name_id, &mut sink, &mut memo);
            let cname = canonical_json(&crate::name::name_json(&sink.st.names, name));
            if absent_names.contains(&cname) {
                continue;
            }
            exported_name_set.insert(name);
            let kind_tag = sec.kind_tag(i);
            if axiom_names.contains(&cname) {
                let (shell, _) = sec.decode_const_shell(i, Some(0), true, &mut sink, &mut memo);
                let is_partial = matches!(shell.kind, Kind::Def { partial: true, .. });
                kind_tags.push((kind_tag, is_partial));
                exported_consts.push(Const {
                    name: shell.name,
                    lparams: shell.lparams,
                    ty: shell.ty,
                    kind: Kind::Axiom,
                    unsafe_: shell.unsafe_,
                });
            } else {
                let c = sec.decode_const(i, None, &mut sink, &mut memo);
                let is_partial = matches!(c.kind, Kind::Def { partial: true, .. });
                kind_tags.push((kind_tag, is_partial));
                exported_consts.push(c);
            }
        }
        for i in 0..sec.wf_count() {
            let name = sec.decode_name(sec.wf_name_id(i), &mut sink, &mut memo);
            if exported_name_set.contains(&name) {
                let (n, info) = sec.decode_wf(i, 0, &mut sink, &mut memo);
                env.wf.insert(n, info);
            }
        }
        for i in 0..sec.structural_count() {
            let name = sec.decode_name(sec.structural_name_id(i), &mut sink, &mut memo);
            if exported_name_set.contains(&name) {
                let (n, info) = sec.decode_structural(i, 0, &mut sink, &mut memo);
                env.structural.insert(n, info);
            }
        }
    }
    let refs: Vec<&Const> = exported_consts.iter().collect();
    let exported_const_bytes = super::const_section::write(&st, &refs, &env);
    h.update(&(exported_const_bytes.len() as u64).to_le_bytes());
    h.update(&exported_const_bytes);
    h.update(&(kind_tags.len() as u64).to_le_bytes());
    for (tag, partial) in kind_tags {
        h.update(&[tag, u8::from(partial)]);
    }

    // Exported records: skip server-only DeclRanges, private non-meta ExtraModUse, and tags on absent declarations.
    let rec_bytes = artifact.section(Section::Records).ok()?;
    let mut rec_names = Names::new();
    let mut rec_count = 0u64;
    let mut rec_hasher = blake3::Hasher::new();
    crate::record_bin::decode_each(&mut rec_names, |n| n, rec_bytes, |names, rec| {
        match &rec {
            Record::DeclRanges { .. } => return,
            Record::ExtraModUse { exported: false, meta: false, .. } => return,
            Record::Tag(_, name) if absent_names.contains(&canonical_json(&crate::name::name_json(names, *name))) => return,
            _ => {}
        }
        let encoded = canonical_json(&rec.to_json(names));
        hash_str(&mut rec_hasher, &encoded);
        rec_count += 1;
    }).ok()?;
    h.update(&rec_count.to_le_bytes());
    h.update(rec_hasher.finalize().as_bytes());

    // Exported Lean extension entries: part [0] only (ignoring [1] server and [2] private).
    if let Ok(entries_bytes) = artifact.section(Section::Entries) {
        let part0 = lean_rt::region::hash_compacted_field(entries_bytes, 0).ok()?;
        h.update(&[1]);
        h.update(&part0);
    } else {
        h.update(&[0]);
    }
    if let Ok(cold_bytes) = artifact.section(Section::ColdEntries) {
        let part0 = lean_rt::region::hash_compacted_field(cold_bytes, 0).ok()?;
        h.update(&[1]);
        h.update(&part0);
    } else {
        h.update(&[0]);
    }

    // Compiled IR: unchanged on proof edits; must be hashed so runtime/meta execution stays sound.
    if let Ok((_, _, ir_hash)) = artifact.place(Section::Ir) {
        h.update(&[1]);
        h.update(&ir_hash);
    } else {
        h.update(&[0]);
    }

    // Exported ModuleData fields: parser, partial_axioms, non-absent renames and recursion cliques.
    hash_str(&mut h, &canonical_json(&output.parser));
    let pa = serde_json::Value::Array(output.partial_axioms.clone());
    hash_str(&mut h, &canonical_json(&pa));

    let visible_renames: Vec<_> = output
        .renames
        .iter()
        .filter(|(stock, ours)| !absent_names.contains(&canonical_json(stock)) && !absent_names.contains(&canonical_json(ours)))
        .collect();
    h.update(&(visible_renames.len() as u64).to_le_bytes());
    for (stock, ours) in visible_renames {
        hash_str(&mut h, &canonical_json(stock));
        hash_str(&mut h, &canonical_json(ours));
    }

    let visible_recursion: Vec<_> = output
        .recursion
        .as_array()
        .into_iter()
        .flatten()
        .filter(|clique| {
            let decls = clique.get("structural").or_else(|| clique.get("wf")).and_then(|v| v.as_array());
            decls.is_none_or(|ds| ds.iter().any(|d| !absent_names.contains(&canonical_json(d))))
        })
        .collect();
    h.update(&(visible_recursion.len() as u64).to_le_bytes());
    for clique in visible_recursion {
        hash_str(&mut h, &canonical_json(clique));
    }

    Some(*h.finalize().as_bytes())
}

/// Fingerprint of a module's transitive import closure's kernel sections (in canonical closure order).
/// When identical to a cached artifact's recorded `kernel_deps_hash`, the cached `Section::Kernel`
/// can be replayed unchanged without re-checking the module's declarations in the kernel.
pub(crate) fn kernel_deps_hash<'a>(closure_kernels: impl IntoIterator<Item = (&'a str, Hash)>) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap kernel deps v1");
    for (name, khash) in closure_kernels {
        hash_str(&mut h, name);
        h.update(&khash);
    }
    *h.finalize().as_bytes()
}

/// Repack an existing cached artifact `src` with an updated `header` / `manifest` and optionally a
/// freshly-checked `new_kernel` section, copying all other sections (`Constants`, `Records`,
/// `Module`, `Entries`, `ColdEntries`, `Ir`) verbatim.
pub(crate) fn repack_artifact(
    src: &Artifact,
    header: &Header,
    manifest: &[ImportRef<'_>],
    new_kernel: Option<&[u8]>,
    out_dir: &Path,
) -> Result<Hash, String> {
    let constants = src.section(Section::Constants)?;
    let records = src.section(Section::Records)?;
    let module = src.section(Section::Module)?;
    let kernel = match new_kernel {
        Some(bytes) => bytes,
        None => src.section(Section::Kernel)?,
    };
    let mut sections: Vec<(Section, &[u8])> = vec![
        (Section::Constants, constants),
        (Section::Records, records),
        (Section::Module, module),
        (Section::Kernel, kernel),
    ];
    if let Ok(entries) = src.section(Section::Entries) {
        sections.push((Section::Entries, entries));
    }
    if let Ok(cold) = src.section(Section::ColdEntries) {
        sections.push((Section::ColdEntries, cold));
    }
    if let Ok(ir) = src.section(Section::Ir) {
        sections.push((Section::Ir, ir));
    }
    crate::artifact::store_refs(out_dir, header, manifest, &sections)
        .map_err(|e| format!("repacking artifact: {e}"))
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn canonical_json(v: &serde_json::Value) -> String {
    match v {
        serde_json::Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            let mut out = String::from("{");
            for (i, k) in keys.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&serde_json::to_string(k).unwrap());
                out.push(':');
                out.push_str(&canonical_json(&map[k]));
            }
            out.push('}');
            out
        }
        serde_json::Value::Array(arr) => {
            let mut out = String::from("[");
            for (i, item) in arr.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&canonical_json(item));
            }
            out.push(']');
            out
        }
        _ => v.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::artifact::{DirectImport, Header, Import, Origin, Section};
    use crate::env::{Block, Const, Env, Hints, Kind, LazyExpr, Store};
    use crate::record::Record;
    use lean_rt::obj::Obj;

    fn make_module_artifact(
        dir: &Path,
        module: &str,
        is_module: bool,
        proof_val: u64,
        def_val: u64,
        add_private_thm: bool,
        line_offset: u32,
        entries_private: &str,
        entries_exported: &str,
    ) -> Artifact {
        let mut st = Store::empty();
        let env = Env::new(Vec::new());
        let prop = st.prop();
        let nat = st.names.of("Nat");
        let nat_e = st.cnst(nat, &[]);

        let thm_name = st.names.of(&format!("{module}.t"));
        let thm_proof = st.nat_lit(proof_val);
        let c_thm = Const {
            name: thm_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(thm_proof), all: Block::Alone },
            unsafe_: false,
        };

        let def_name = st.names.of(&format!("{module}.d"));
        let def_body = st.nat_lit(def_val);
        let c_def = Const {
            name: def_name,
            lparams: vec![],
            ty: nat_e,
            kind: Kind::Def { value: def_body, hints: Hints::Regular(1), all: Block::Alone, partial: false },
            unsafe_: false,
        };

        let priv_name = st.names.of(&format!("_private.{module}.0.{module}.helper"));
        let priv_proof = st.nat_lit(proof_val + 1);
        let c_priv = Const {
            name: priv_name,
            lparams: vec![],
            ty: prop,
            kind: Kind::Thm { value: LazyExpr::ready(priv_proof), all: Block::Alone },
            unsafe_: false,
        };

        let mut consts: Vec<&Const> = vec![&c_thm, &c_def];
        if add_private_thm {
            consts.push(&c_priv);
        }
        let const_bytes = super::super::const_section::write(&st, &consts, &env);

        let mut records = vec![
            Record::DeclRanges { name: thm_name, range: [1 + line_offset, 0, 0, 2 + line_offset, 0, 0], selection: [1 + line_offset, 0, 0, 1 + line_offset, 1, 1] },
            Record::DeclRanges { name: def_name, range: [3 + line_offset, 0, 0, 4 + line_offset, 0, 0], selection: [3 + line_offset, 0, 0, 3 + line_offset, 1, 1] },
        ];
        if add_private_thm {
            records.push(Record::DeclRanges { name: priv_name, range: [5 + line_offset, 0, 0, 6 + line_offset, 0, 0], selection: [5 + line_offset, 0, 0, 5 + line_offset, 1, 1] });
        }
        let rec_bytes = crate::record_bin::encode(&st.names, &records);

        let absent = if is_module && add_private_thm {
            vec![crate::name::name_json(&st.names, priv_name)]
        } else {
            vec![]
        };
        let axioms = if is_module {
            vec![crate::name::name_json(&st.names, thm_name), crate::name::name_json(&st.names, def_name)]
        } else {
            vec![]
        };
        let visibility = if is_module {
            serde_json::json!({"module": true, "absent": absent, "axioms": axioms, "unknown": []})
        } else {
            serde_json::json!({"module": false})
        };
        let data = ModuleData {
            imports: vec![],
            parser: serde_json::json!([]),
            visibility,
            renames: vec![],
            recursion: serde_json::json!([]),
            partial_axioms: vec![],
            entries_immutable: Some(true),
            ir_immutable: Some(true),
            ir_exts: Some(vec![]),
            ir_decls: Some(vec![]),
            cold_entries_immutable: None,
            cold_entries_exts: None,
            kernel_limits: None,
        };
        let mod_bytes = serde_json::to_vec(&data).unwrap();

        let entries_obj = Obj::ctor(0, [Obj::string(entries_exported), Obj::string("srv"), Obj::string(entries_private)], 0);
        let entries_comp = lean_rt::region::compact(entries_obj.borrow(), 0x5b00_0000_0000, &mut |_| unreachable!()).unwrap();

        let header = Header {
            module: module.into(),
            origin: Origin::Built,
            base: [7; 32],
            direct: vec![],
        };
        let manifest: Vec<Import> = vec![];
        let hash = crate::artifact::store(
            dir,
            &header,
            &manifest,
            &[
                (Section::Constants, &const_bytes),
                (Section::Records, &rec_bytes),
                (Section::Module, &mod_bytes),
                (Section::Kernel, b"kernel-stub"),
                (Section::Entries, &entries_comp.bytes),
                (Section::Ir, b"ir-stub"),
            ],
        )
        .unwrap();
        Artifact::open(dir, &hash).unwrap()
    }

    #[test]
    fn public_interface_hash_cuts_off_private_proof_and_decl_range_edits() {
        let dir = std::env::temp_dir().join(format!("leap-interface-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let base = make_module_artifact(&dir, "M", true, 1, 10, false, 0, "priv1", "exp1");
        // Changing theorem proof, unexposed def body, adding a private theorem, shifting lines, and changing private entries
        // all produce a different full artifact hash but the EXACT SAME public interface hash!
        let private_edit = make_module_artifact(&dir, "M", true, 999, 20, true, 15, "priv2", "exp1");
        assert_ne!(base.hash, private_edit.hash);
        assert_eq!(
            public_interface_hash(&base, |_, _| None),
            public_interface_hash(&private_edit, |_, _| None),
        );

        // Changing exported entries invalidates public interface hash.
        let exported_edit = make_module_artifact(&dir, "M", true, 1, 10, false, 0, "priv1", "exp2");
        assert_ne!(
            public_interface_hash(&base, |_, _| None),
            public_interface_hash(&exported_edit, |_, _| None),
        );

        // Non-module files fail closed to full artifact hash.
        let legacy1 = make_module_artifact(&dir, "Legacy", false, 1, 10, false, 0, "p1", "e1");
        let legacy2 = make_module_artifact(&dir, "Legacy", false, 2, 10, false, 0, "p1", "e1");
        assert_eq!(public_interface_hash(&legacy1, |_, _| None), legacy1.hash);
        assert_ne!(public_interface_hash(&legacy1, |_, _| None), public_interface_hash(&legacy2, |_, _| None));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repack_artifact_updates_manifest_and_preserves_sections() {
        let dir = std::env::temp_dir().join(format!("leap-repack-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let src = make_module_artifact(&dir, "A", true, 1, 10, false, 0, "p", "e");
        let new_header = Header {
            module: "A".into(),
            origin: Origin::Built,
            base: [7; 32],
            direct: vec![DirectImport { module: "B".into(), public: true, all: false, meta: false }],
        };
        let imp = crate::artifact::ImportRef { module: "B", hash: [42; 32], stand_in: false };
        let repacked_hash = repack_artifact(&src, &new_header, &[imp], None, &dir).unwrap();
        assert_ne!(repacked_hash, src.hash);
        let repacked = Artifact::open(&dir, &repacked_hash).unwrap();
        repacked.verify().unwrap();
        assert_eq!(repacked.header, new_header);
        assert_eq!(repacked.manifest().unwrap().len(), 1);
        assert_eq!(repacked.manifest().unwrap()[0].hash, [42; 32]);
        assert_eq!(repacked.section(Section::Kernel).unwrap(), b"kernel-stub");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn public_interface_hash_requires_full_hash_for_meta_and_all_imports() {
        let dir = std::env::temp_dir().join(format!("leap-interface-meta-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let base = make_module_artifact(&dir, "R", true, 1, 10, false, 0, "p", "e");
        let new_header = Header {
            module: "R".into(),
            origin: Origin::Built,
            base: [7; 32],
            direct: vec![
                DirectImport { module: "PubOnly".into(), public: true, all: false, meta: false },
                DirectImport { module: "PubMeta".into(), public: true, all: false, meta: true },
                DirectImport { module: "PubAll".into(), public: true, all: true, meta: false },
                DirectImport { module: "PrivMeta".into(), public: false, all: false, meta: true },
                DirectImport { module: "PrivOnly".into(), public: false, all: false, meta: false },
            ],
        };
        let repacked_hash = repack_artifact(&base, &new_header, &[], None, &dir).unwrap();
        let art = Artifact::open(&dir, &repacked_hash).unwrap();
        let seen = std::cell::RefCell::new(Vec::<(String, bool)>::new());
        let h1 = public_interface_hash(&art, |m, require_full| {
            seen.borrow_mut().push((m.to_owned(), require_full));
            Some(if require_full { [1; 32] } else { [2; 32] })
        });
        assert_eq!(
            *seen.borrow(),
            vec![
                ("PubOnly".to_owned(), false),
                ("PubMeta".to_owned(), true),
                ("PubAll".to_owned(), true),
                ("PrivMeta".to_owned(), true),
            ],
            "public meta, public all, and private meta edges must require full artifact hashes; plain public uses public hash; private non-meta is omitted",
        );
        // Changing PubMeta's full artifact hash while keeping its public hash fixed must change R's public interface hash.
        let h2 = public_interface_hash(&art, |m, require_full| {
            if m == "PubMeta" && require_full { Some([9; 32]) } else if require_full { Some([1; 32]) } else { Some([2; 32]) }
        });
        assert_ne!(h1, h2);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
