//! Reading the elaboration data `TermElab.lean meta` wrote.
use super::*;
use crate::json::J;
use crate::meta::discr::TrieRead;
use crate::record::{Record, Tag};
use std::io::BufRead;

fn name(names: &mut Names, v: &J) -> Name {
    let mut n = Name::ANON;
    for c in v.as_array().expect("name") {
        n = match c {
            J::Str(s) => names.str(n, s),
            c => names.num(n, c.as_u64().expect("name component")),
        };
    }
    n
}

fn opt_name(names: &mut Names, v: &J) -> Option<Name> {
    if v.is_null() { None } else { Some(name(names, v)) }
}

fn u(v: &J) -> u32 {
    v.as_u64().expect("integer") as u32
}

impl Info {
    /// The data `TermElab.lean meta` wrote to `dir`: `head.jsonl`, then `i.jsonl` for each module in import order
    /// (`modules.txt`).
    pub fn load(names: &mut Names, dir: &std::path::Path) -> Info {
        let modules = std::fs::read_to_string(dir.join("modules.txt")).expect("modules.txt").lines().count();
        let files = std::iter::once("head.jsonl".to_string()).chain((0..modules).map(|i| format!("{i}.jsonl")));
        let mut info = Info::default();
        for (k, f) in files.enumerate() {
            // `head.jsonl` holds Lean's builtin entries, which every declaration sees.
            let module = if k == 0 { ALWAYS } else { k as u32 - 1 };
            let input = std::io::BufReader::new(std::fs::File::open(dir.join(&f)).unwrap_or_else(|e| panic!("{f}: {e}")));
            for line in input.lines() {
                let line = line.expect("read meta");
                if line.is_empty() {
                    continue;
                }
                let v = J::parse(&line);
                info.record(names, &v, module);
            }
        }
        info.view(names, |_, _| true);
        info
    }
    /// Make the maps of entries modules add ([`Added`], instances) from those `sees` holds, in load order: what a
    /// declaration seeing them sees. `sees(m, private_name)` decides for an entry of module `m` whose declaration
    /// has a private name or not: Lean exports an instance on a private name only at the private level, and a default
    /// instance only when its constant is at the exported level, which an instance is when its name is not private.
    pub fn view(&mut self, names: &Names, sees: impl Fn(u32, bool) -> bool) {
        self.priorities.clear();
        self.view_prio.clear();
        self.red.clear();
        self.default_instances.clear();
        self.custom_eliminators.clear();
        self.ext_theorems.clear();
        self.congr_thms.clear();
        self.refl_lemmas.clear();
        self.monotone_lemmas.clear();
        self.unification_hints = UnificationHints::default();
        self.match_patterns.clear();
        self.coes.clear();
        self.aliases.clear();
        self.namespaces.clear();
        self.eqns.clear();
        for i in 0..self.added.len() {
            let (m, a) = self.added[i].clone();
            let private_name = match &a {
                Added::DefaultInstance { inst, .. } => names.is_private(*inst),
                _ => false,
            };
            if sees(m, private_name) {
                self.apply(a);
            }
        }
        let visible: Vec<bool> = self.instances.iter().map(|e| sees(e.module, names.is_private(e.name))).collect();
        self.build_instance_trie(&visible);
    }
    /// Take up an entry a module added into the maps a declaration seeing it consults.
    pub(super) fn apply(&mut self, a: Added) {
        match a {
            Added::Red(n, r) => {
                self.red.insert(n, r);
            }
            Added::DefaultInstance { class, inst, prio } => self.default_instances.entry(class).or_default().push((inst, prio)),
            Added::CustomEliminator { induction, types, elim } => {
                self.custom_eliminators.insert((induction, types), elim);
            }
            Added::Ext(e) => self.ext_theorems.push_back(e),
            Added::Congr { fun, thm } => {
                // `addSimpCongrTheoremEntry`'s insertion: before the first of no higher priority.
                let es = self.congr_thms.entry(fun).or_default();
                let at = es.iter().position(|e| thm.prio >= e.prio).unwrap_or(es.len());
                es.insert(at, thm);
            }
            Added::Refl(n, keys) => self.refl_lemmas.push_back((n, keys)),
            Added::Monotone(n, keys) => self.monotone_lemmas.push_back((n, keys)),
            Added::UnificationHint(entry) => self.unification_hints.push(entry),
            Added::MatchPattern(n) => {
                self.match_patterns.insert(n);
            }
            Added::Coe(n, c) => {
                self.coes.insert(n, c);
            }
            Added::Alias(a, t) => {
                // As Lean's `addAliasEntry`: a new target goes first.
                let ts = self.aliases.entry(a).or_default();
                if !ts.contains(&t) {
                    ts.insert(0, t);
                }
            }
            Added::Namespace(n) => {
                self.namespaces.insert(n);
            }
            Added::Eqns(n, thms) => {
                self.eqns.insert(n, thms);
            }
        }
    }
    /// The instance index of the visible instances from the exported keys. Re-registered instances keep their first
    /// visible slot with the last visible priority.
    fn build_instance_trie(&mut self, visible: &[bool]) {
        let mut first: FxHashMap<Name, u32> = FxHashMap::default();
        let mut last_prio: FxHashMap<Name, u32> = FxHashMap::default();
        for (i, e) in self.instances.iter().enumerate() {
            if visible[i] {
                first.entry(e.name).or_insert(i as u32);
                last_prio.insert(e.name, self.inst_prio[i]);
            }
        }
        self.inst_trie = crate::meta::discr::Trie::new();
        self.inst_index.clear();
        for (i, ks) in self.inst_keys.iter().enumerate() {
            if !visible[i] {
                continue;
            }
            let e = &self.instances[i];
            self.inst_index.insert(e.name, i as u32);
            if first[&e.name] == i as u32 {
                self.inst_trie.insert(ks, i as u32);
            }
        }
        for (e, _) in self.instances.iter_mut().zip(visible).filter(|(_, v)| **v) {
            e.prio = last_prio[&e.name];
        }
    }
    /// Lean's `SimpTheorems.erase` of declaration `decl` used in direction `inv` from simp set `set`
    /// (`attribute [-simp]`): its theorems, or failing those its converse's, and its declaration to unfold and
    /// equation lemmas. Whether there was anything to erase.
    pub fn erase_simp(&mut self, set: Name, decl: Name, inv: bool) -> bool {
        let flat = self.simp_sets.get(&set).copied();
        let s = self.simp_data.entry(set).or_default();
        let unfolds = s.is_unfold(flat, decl) || s.unfold_thms.contains_key(&decl) || flat.is_some_and(|f| f.unfold_thms(decl).is_some());
        if s.is_lemma(flat, (decl, inv)) || unfolds {
            s.erase_core(flat, (decl, inv));
            true
        } else if s.is_lemma(flat, (decl, !inv)) {
            s.erase_core(flat, (decl, !inv));
            true
        } else {
            false
        }
    }
    /// Lean's scoped extension applies a permanent entry to every state on the stack. A local
    /// entry reaches the states down to its delimiting scope. Save a set only when a local entry
    /// first changes it at that depth; imported flat sets remain mapped throughout.
    fn update_simp_set<T: Clone>(&mut self, name: Name, depth: Option<usize>, entry: T, mut apply: impl FnMut(&mut SimpSet, T)) {
        if let Some(d) = depth {
            let start = self.saved_simp.partition_point(|s| s.depth < d);
            let end = self.saved_simp.partition_point(|s| s.depth <= d);
            if !self.saved_simp[start..end].iter().any(|s| s.name == name) {
                let previous = match self.saved_simp[end..].iter().find(|s| s.name == name) {
                    Some(inner) => inner.previous.clone(),
                    None => self.simp_data.get(&name).cloned(),
                };
                self.saved_simp.insert(end, SavedSimpSet { depth: d, name, previous });
            }
        }
        let start = depth.map_or(0, |d| self.saved_simp.partition_point(|s| s.depth <= d));
        if start < self.saved_simp.len() {
            for saved in &mut self.saved_simp[start..] {
                if saved.name == name {
                    apply(saved.previous.get_or_insert_with(Default::default), entry.clone());
                }
            }
        }
        apply(self.simp_data.entry(name).or_default(), entry);
    }

    pub fn leave_local_simp_scope(&mut self, depth: usize) {
        while self.saved_simp.last().is_some_and(|s| s.depth >= depth) {
            let saved = self.saved_simp.pop().expect("a saved simp scope");
            if let Some(previous) = saved.previous {
                self.simp_data.insert(saved.name, previous);
            } else {
                self.simp_data.remove(&saved.name);
            }
        }
    }

    /// The simp set `n` as a run sees it: the mapped set and what the run added to it.
    pub fn simp_set(&self, n: Name) -> Option<SimpSetView<'_>> {
        let (flat, added) = (self.simp_sets.get(&n), self.simp_data.get(&n));
        (flat.is_some() || added.is_some()).then_some(SimpSetView { flat, added: added.map(|s| &**s) })
    }
    /// Every simp set as a run sees it.
    pub fn simp_sets_all(&self) -> impl Iterator<Item = SimpSetView<'_>> + '_ {
        let names = self.simp_sets.names().chain(self.simp_data.keys().copied().filter(|n| !self.simp_sets.contains_key(n)));
        names.filter_map(|n| self.simp_set(n))
    }
    /// The discrimination tree keys of the `i`-th instance.
    pub fn inst_keys(&self, i: usize) -> &[crate::meta::discr::Key] {
        &self.inst_keys[i]
    }
    /// Take up one record of `TermElab.lean meta` that module `module` adds while it is elaborated: as loading
    /// does, and into the maps at once (instances are left to the caller's instance index; simp theorems go after
    /// the mapped sets', see [`Info::simp_set`]). Whether it added instances is returned.
    pub fn add_record(&mut self, names: &mut Names, r: &Record, module: u32) -> bool {
        let (added, instances) = (self.added.len(), self.instances.len());
        self.apply_record(names, r, module, None);
        for i in added..self.added.len() {
            let a = self.added[i].1.clone();
            self.apply(a);
        }
        self.instances.len() > instances
    }
    fn record(&mut self, names: &mut Names, v: &J, module: u32) {
        let r = Record::from_json(names, v).unwrap_or_else(|e| panic!("elaboration data: {e}"));
        self.apply_record(names, &r, module, None);
    }

    /// Take up record `r` of module `module`: into the maps, or into `added` for what applies in order.
    pub(crate) fn apply_record(&mut self, names: &mut Names, r: &Record, module: u32, local_depth: Option<usize>) {
        if self.source_order.last() != Some(&module) && !self.source_order.contains(&module) {
            self.source_order.push(module);
        }
        let keys = |names: &mut Names, big_lits: &mut FxHashMap<num_bigint::BigUint, u32>, ks: &[String]| -> Vec<Key> {
            ks.iter().map(|k| crate::meta::discr::parse_key(names, big_lits, k)).collect()
        };
        match r {
            Record::Reducibility { name, status, scope } => {
                let red = match status.as_str() {
                    "reducible" => Red::Reducible,
                    "irreducible" => Red::Irreducible,
                    "implicitReducible" => Red::ImplicitReducible,
                    "instanceReducible" => Red::InstanceReducible,
                    _ => Red::Semireducible,
                };
                // Only global reducibility; scoped entries are rare.
                if scope.is_none() {
                    self.added.push((module, Added::Red(*name, red)));
                }
            }
            Record::SimpThm { set, thm, proof, inv, keys: ks, priority, post, perm, rfl, scope, .. } => {
                let (Some(origin), Some(proof)) = (*thm, *proof) else { return };
                let thm = SimpThm {
                    origin, inv: *inv, proof, prio: *priority, post: *post, perm: *perm, rfl: *rfl, scope: *scope,
                    keys: keys(names, &mut self.big_lits, ks), module,
                };
                let flat = self.simp_sets.get(set).copied();
                self.update_simp_set(*set, local_depth, thm, |s, thm| s.add_thm(flat, thm));
            }
            Record::SimpUnfold { set, unfold, scope } => {
                // Lean's `addDeclToUnfoldCore`: `toUnfold` is a set.
                self.update_simp_set(*set, local_depth, (*unfold, *scope, module), |s, u| {
                    s.unfold_erased.remove(&u.0);
                    if !s.unfold.iter().any(|old| old.0 == u.0) { s.unfold.push(u); }
                });
            }
            Record::SimpUnfoldThms { set, unfold, thms, .. } => {
                self.update_simp_set(*set, local_depth, (thms.clone(), module), |s, entry| {
                    s.unfold_thms.insert(*unfold, entry);
                });
            }
            Record::Simproc { name, set, post, keys: ks, scope, .. } => {
                let keys = keys(names, &mut self.big_lits, ks);
                self.simprocs.push(SimprocEntry { name: *name, set: *set, post: *post, keys, scope: *scope, module });
            }
            Record::Instance { name, class, priority, synth_order, scope, keys: ks } => {
                let e = InstEntry {
                    name: *name, class: class.unwrap_or(Name::ANON), prio: *priority,
                    synth_order: std::rc::Rc::new(synth_order.clone()), scope: *scope, module,
                };
                let keys = keys(names, &mut self.big_lits, ks);
                self.inst_prio.push(e.prio);
                self.instances.push(e);
                self.inst_keys.push(keys);
            }
            Record::DefaultInstance { name, class, priority } => {
                self.added.push((module, Added::DefaultInstance { class: *class, inst: *name, prio: *priority }));
            }
            Record::Class { name, out_params, out_level_params } => {
                self.classes.insert(*name, ClassInfo { out_params: out_params.clone(), out_level_params: out_level_params.clone() });
            }
            Record::Structure { name, field_names, fields, parents, resolution_order } => {
                let fields = fields.iter().map(|f| FieldInfo {
                    name: f.name,
                    proj_fn: f.proj_fn,
                    subobject: f.subobject,
                    bi: match f.binder_info.as_str() {
                        "implicit" => BI::Implicit,
                        "strictImplicit" => BI::StrictImplicit,
                        "instImplicit" => BI::Inst,
                        _ => BI::Default,
                    },
                }).collect();
                let parents = parents.iter().map(|p| ParentInfo { struct_name: p.struct_name, subobject: p.subobject, proj_fn: p.proj_fn }).collect();
                self.structures.insert(*name, StructInfo { field_names: field_names.clone(), fields, parents, resolution_order: resolution_order.clone() });
            }
            Record::AuxParentProjection { name, nparams, from_class } => {
                self.aux_parent_projections.insert(*name, (*nparams, *from_class));
            }
            Record::Projection { name, ctor, nparams, i, from_class } => {
                self.projections.insert(*name, ProjInfo { ctor: *ctor, nparams: *nparams, i: *i, from_class: *from_class });
            }
            Record::Matcher { name, num_params, num_discrs, alt_num_params, alt_infos, u_elim_pos, discr_infos, overlaps } => {
                let m = MatcherInfo {
                    num_params: *num_params,
                    num_discrs: *num_discrs,
                    alt_num_params: alt_num_params.clone(),
                    alt_infos: alt_infos.iter().map(|a| AltInfo { num_fields: a.num_fields, num_overlaps: a.num_overlaps, has_unit_thunk: a.has_unit_thunk }).collect(),
                    uelim_pos: *u_elim_pos,
                    discr_hnames: discr_infos.clone(),
                    overlaps: overlaps.clone(),
                };
                self.matchers.insert(*name, m);
            }
            Record::SparseCasesOn { name, ind_name, major_pos, arity, ctors } => {
                self.sparse_cases_on.insert(*name, SparseCasesOnInfo { ind: *ind_name, major_pos: *major_pos, arity: *arity, ctors: ctors.clone() });
            }
            Record::CustomEliminator { name, induction, type_names, scope } => {
                if scope.is_none() {
                    self.added.push((module, Added::CustomEliminator { induction: *induction, types: type_names.clone(), elim: *name }));
                }
            }
            Record::Ext { name, priority, keys: ks, scope } => {
                if scope.is_none() {
                    let keys = keys(names, &mut self.big_lits, ks);
                    self.added.push((module, Added::Ext(ExtEntry { name: *name, prio: *priority, keys })));
                }
            }
            Record::Congr { name, fun, hyps, priority, scope } => {
                if scope.is_none() {
                    self.added.push((module, Added::Congr { fun: *fun, thm: CongrThm { name: *name, hyps: hyps.clone(), prio: *priority } }));
                }
            }
            Record::Refl { name, keys: ks, scope } => {
                if scope.is_none() {
                    let keys = keys(names, &mut self.big_lits, ks);
                    self.added.push((module, Added::Refl(*name, keys)));
                }
            }
            Record::PartialFixpointMonotone { name, keys: ks, scope } => {
                if scope.is_none() {
                    let keys = keys(names, &mut self.big_lits, ks);
                    self.added.push((module, Added::Monotone(*name, keys)));
                }
            }
            Record::UnificationHint { name, keys: ks, scope } => {
                let keys = keys(names, &mut self.big_lits, ks);
                let entry = UnificationHintEntry { name: *name, scope: *scope, keys };
                self.added.push((module, Added::UnificationHint(entry)));
            }
            Record::Eqns { name, thms } => self.added.push((module, Added::Eqns(*name, thms.clone()))),
            Record::NoIndex { name, inv, keys: kss } => {
                let keys = kss.iter().map(|ks| keys(names, &mut self.big_lits, ks)).collect();
                self.no_index_keys.insert((*name, *inv), keys);
            }
            Record::NoConfusion { name, .. } => { self.no_confusion.insert(*name); }
            Record::Coe { name, ty, num_args, coercee, .. } => {
                let kind = match ty.as_str() {
                    "coeFun" => CoeKind::CoeFun,
                    "coeSort" => CoeKind::CoeSort,
                    _ => CoeKind::Coe,
                };
                self.added.push((module, Added::Coe(*name, CoeInfo { kind, num_args: *num_args, coercee: *coercee })));
            }
            Record::Alias { name, target } => self.added.push((module, Added::Alias(*name, *target))),
            Record::StructuralRec { name, rec_arg_pos } => { self.structural_rec.insert(*name, *rec_arg_pos); }
            Record::Tag(tag, name) => {
                let name = *name;
                match tag {
                    Tag::Recursive => { self.recursive.insert(name); }
                    Tag::WfRec => { self.wf_rec.insert(name); }
                    Tag::PartialFixpoint => { self.partial_fixpoint.insert(name); }
                    Tag::Defeq => { self.defeq.insert(name); }
                    Tag::BackwardDefeq => { self.backward_defeq.insert(name); }
                    Tag::MatchPattern => self.added.push((module, Added::MatchPattern(name))),
                    Tag::AuxRecursor => { self.aux_recursors.insert(name); }
                    Tag::ElabAsElim => { self.elab_as_elim.insert(name); }
                    Tag::ElabWithoutExpectedType => { self.elab_without_expected_type.insert(name); }
                    Tag::CoeDecl => { self.coe_decls.insert(name); }
                    Tag::Protected => { self.protected.insert(name); }
                    Tag::Namespace => self.added.push((module, Added::Namespace(name))),
                    Tag::Meta | Tag::Noncomputable | Tag::CtorElim | Tag::MatcherLike => {}
                }
            }
            Record::FunIndInfo { .. } | Record::CongrKinds { .. } | Record::Macro { .. }
            | Record::TermElab { .. } | Record::DeprecatedArg { .. } | Record::GrindSymbolPrio { .. } | Record::GrindEmatch { .. }
            | Record::GrindExt { .. } | Record::GrindCases { .. } | Record::GrindInj { .. } | Record::GrindFunCC { .. }
            | Record::DeclRanges { .. } => {}
        }
    }
}

impl SimpSet {
    /// The local theorem at these exact keys and phase. Replacements of mapped theorems live
    /// outside the local trees; the lowest index preserves insertion order in either case.
    fn find_thm(&self, proof: Name, post: bool, keys: &[Key]) -> Option<usize> {
        let trie = if post { &self.post } else { &self.pre };
        let mut node = Some(0);
        for &key in keys {
            node = node.and_then(|n| if key == Key::Star { trie.star(n) } else { trie.child(n, key) });
            if node.is_none() { break; }
        }
        let tree = node.into_iter().flat_map(|n| trie.vals(n)).copied()
            .filter(|&i| self.thms[i as usize].proof == proof).map(|i| i as usize);
        let replacements = self.replaced.values().copied().filter(|&i| {
            let t = &self.thms[i as usize];
            t.post == post && t.proof == proof && t.keys == keys
        }).map(|i| i as usize);
        tree.chain(replacements).min()
    }
    /// Lean's `addSimpTheorem`: the converse of `thm`'s declaration erased if the set has it, then `thm` added, in
    /// place of a theorem with the same proof at the same keys (`insertVal`), a later one of the run's or else a
    /// mapped one of `flat`.
    fn add_thm(&mut self, flat: Option<FlatSet>, thm: SimpThm) {
        let converse = (thm.origin, !thm.inv);
        if self.is_lemma(flat, converse) {
            self.erase_core(flat, converse);
        }
        self.lemma_names.insert((thm.origin, thm.inv));
        if let Some(j) = self.find_thm(thm.proof, thm.post, &thm.keys) {
            self.thms[j] = thm;
        } else if let Some(i) = flat.and_then(|f| f.find(thm.post, &thm.keys, thm.proof)) {
            self.replaced.insert(i, self.thms.len() as u32);
            self.thms.push(thm);
        } else {
            let i = self.thms.len() as u32;
            if thm.post { self.post.insert(&thm.keys, i) } else { self.pre.insert(&thm.keys, i) }
            self.thms.push(thm);
        }
    }
    /// Lean's `isLemma`: whether the set has a theorem of `(declaration, inv)` it did not erase since.
    fn is_lemma(&self, flat: Option<FlatSet>, k: (Name, bool)) -> bool {
        self.lemma_names.contains(&k) || (!self.erased.contains(&k) && flat.is_some_and(|f| f.has_lemma(k.0, k.1)))
    }
    fn is_unfold(&self, flat: Option<FlatSet>, decl: Name) -> bool {
        self.unfold.iter().any(|u| u.0 == decl) || (!self.unfold_erased.contains(&decl) && flat.is_some_and(|f| f.unfold().any(|u| u.0 == decl)))
    }
    /// Lean's `eraseCore`: the theorems of `(declaration, inv)` erased, the declaration no longer unfolded, and its
    /// equation lemmas erased.
    fn erase_core(&mut self, flat: Option<FlatSet>, k: (Name, bool)) {
        self.erased.insert(k);
        self.lemma_names.remove(&k);
        self.unfold.retain(|u| u.0 != k.0);
        self.unfold_erased.insert(k.0);
        let thms: Option<Vec<Name>> = match self.unfold_thms.get(&k.0) {
            Some((ns, _)) => Some(ns.clone()),
            None => flat.and_then(|f| f.unfold_thms(k.0)).map(|(ns, _)| ns.to_vec()),
        };
        for t in thms.into_iter().flatten() {
            if !self.erased.contains(&(t, false)) {
                self.erase_core(flat, (t, false));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn thm(keys: Vec<Key>, post: bool, prio: u32) -> SimpThm {
        SimpThm { origin: Name(1), proof: Name(2), inv: false, prio, post, perm: false,
            rfl: false, scope: None, keys, module: 0 }
    }

    #[test]
    fn insertion_replaces_only_matching_proof_path_and_phase() {
        let mut set = SimpSet::default();
        let keys = vec![Key::Const(Name(3), 1), Key::Star];
        set.add_thm(None, thm(keys.clone(), true, 10));
        set.add_thm(None, thm(vec![Key::Other], true, 20));
        set.add_thm(None, thm(keys.clone(), false, 30));
        let mut other = thm(keys.clone(), true, 40);
        other.proof = Name(4);
        set.add_thm(None, other);
        set.add_thm(None, thm(keys.clone(), true, 50));
        assert_eq!(set.thms.len(), 4);
        assert_eq!(set.thms.iter().map(|t| t.prio).collect::<Vec<_>>(), vec![50, 20, 30, 40]);
        set.erase_core(None, (Name(1), false));
        set.add_thm(None, thm(keys, true, 60));
        assert_eq!(set.thms.len(), 4);
        assert_eq!(set.thms[0].prio, 60);
    }

    #[test]
    fn local_simp_replacement_restores_imported_theorem() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Const(Name(3), 1), Key::Star];
        let mut imported = thm(keys.clone(), true, 60);
        imported.module = 4;
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        info.update_simp_set(set, None, imported, add);
        info.update_simp_set(set, Some(1), thm(keys, true, 80), add);
        info.leave_local_simp_scope(1);
        let restored = info.simp_set(set).unwrap().thm(0);
        assert_eq!((restored.module, restored.prio), (4, 60));
    }

    #[test]
    fn local_simp_scope_keeps_later_global_registrations_in_order() {
        let mut info = Info::default();
        let set = Name(5);
        let keys = vec![Key::Star];
        let add = |s: &mut SimpSet, t| s.add_thm(None, t);
        info.update_simp_set(set, Some(1), thm(keys.clone(), true, 10), add);
        let mut other = thm(keys.clone(), true, 20);
        other.proof = Name(6);
        info.update_simp_set(set, None, other, add);
        info.update_simp_set(set, Some(2), thm(keys.clone(), true, 30), add);
        info.update_simp_set(set, None, thm(keys.clone(), true, 40), add);
        info.update_simp_set(set, Some(2), thm(keys, true, 50), add);
        info.leave_local_simp_scope(2);
        assert_eq!(info.simp_set(set).unwrap().thm(0).prio, 40);
        info.leave_local_simp_scope(1);
        let view = info.simp_set(set).unwrap();
        assert_eq!((view.thm(0).proof, view.thm(0).prio), (Name(6), 20));
        assert_eq!((view.thm(1).proof, view.thm(1).prio), (Name(2), 40));
    }

    #[test]
    fn mapped_replacements_remain_replaceable_outside_local_tries() {
        let mut set = SimpSet::default();
        let keys = vec![Key::Star];
        set.thms.push(thm(keys.clone(), true, 10));
        set.replaced.insert(12, 0);
        set.add_thm(None, thm(keys, true, 20));
        assert_eq!(set.thms.len(), 1);
        assert_eq!(set.thms[0].prio, 20);
        assert_eq!(set.replaced[&12], 0);
    }
}

impl Clone for Info {
    fn clone(&self) -> Self {
        Self {
            big_lits: self.big_lits.clone(),
            simp_sets: self.simp_sets.clone(),
            simp_data: self.simp_data.clone(),
            saved_simp: self.saved_simp.clone(),
            simprocs: self.simprocs.clone(),
            red: self.red.clone(),
            instances: self.instances.clone(),
            inst_keys: self.inst_keys.clone(),
            inst_prio: self.inst_prio.clone(),
            added: self.added.clone(),
            namespace_modules: self.namespace_modules.clone(),
            namespace_indexed: self.namespace_indexed,
            source_order: self.source_order.clone(),
            inst_trie: self.inst_trie.clone(),
            inst_index: self.inst_index.clone(),
            default_instances: self.default_instances.clone(),
            classes: self.classes.clone(),
            structures: self.structures.clone(),
            aux_parent_projections: self.aux_parent_projections.clone(),
            projections: self.projections.clone(),
            matchers: self.matchers.clone(),
            sparse_cases_on: self.sparse_cases_on.clone(),
            aux_recursors: self.aux_recursors.clone(),
            match_patterns: self.match_patterns.clone(),
            no_confusion: self.no_confusion.clone(),
            elab_as_elim: self.elab_as_elim.clone(),
            elab_without_expected_type: self.elab_without_expected_type.clone(),
            coes: self.coes.clone(),
            coe_decls: self.coe_decls.clone(),
            aliases: self.aliases.clone(),
            protected: self.protected.clone(),
            namespaces: self.namespaces.clone(),
            recursive: self.recursive.clone(),
            structural_rec: self.structural_rec.clone(),
            custom_eliminators: self.custom_eliminators.clone(),
            ext_theorems: self.ext_theorems.clone(),
            refl_lemmas: self.refl_lemmas.clone(),
            monotone_lemmas: self.monotone_lemmas.clone(),
            unification_hints: self.unification_hints.clone(),
            congr_thms: self.congr_thms.clone(),
            no_index_keys: self.no_index_keys.clone(),
            defeq: self.defeq.clone(),
            backward_defeq: self.backward_defeq.clone(),
            eqns: self.eqns.clone(),
            wf_rec: self.wf_rec.clone(),
            partial_fixpoint: self.partial_fixpoint.clone(),
            view_prio: self.view_prio.clone(),
            priorities: self.priorities.clone(),
            // The memo of module views belongs to the run, not to a saved environment.
            views: Default::default(),
        }
    }
}

impl Clone for SimpThm {
    fn clone(&self) -> Self {
        Self {
            origin: self.origin.clone(),
            inv: self.inv.clone(),
            proof: self.proof.clone(),
            prio: self.prio.clone(),
            post: self.post.clone(),
            perm: self.perm.clone(),
            rfl: self.rfl.clone(),
            scope: self.scope.clone(),
            keys: self.keys.clone(),
            module: self.module.clone(),
        }
    }
}

impl Clone for SimpSet {
    fn clone(&self) -> Self {
        Self {
            thms: self.thms.clone(),
            pre: self.pre.clone(),
            post: self.post.clone(),
            unfold: self.unfold.clone(),
            unfold_thms: self.unfold_thms.clone(),
            erased: self.erased.clone(),
            lemma_names: self.lemma_names.clone(),
            unfold_erased: self.unfold_erased.clone(),
            replaced: self.replaced.clone(),
        }
    }
}

impl Clone for SimprocEntry {
    fn clone(&self) -> Self {
        Self {
            name: self.name.clone(),
            set: self.set.clone(),
            post: self.post.clone(),
            keys: self.keys.clone(),
            scope: self.scope.clone(),
            module: self.module.clone(),
        }
    }
}

impl Clone for SimpSets {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}

impl Info {
    /// A declaration-time import view shares immutable metadata and borrows the module-view memo while it is
    /// constructed. The memo belongs to the run, rather than to any saved environment.
    pub(crate) fn clone_module_view(&mut self, names: &Names, modules: &crate::modules::Modules,
        visible: &crate::modules::ModuleSet, instances: usize) -> Self {
        let mut info = self.clone();
        if info.instances.len() > instances { info.instances.truncate(instances); }
        info.views = std::mem::take(&mut self.views);
        info.module_view(names, modules, visible);
        self.views = std::mem::take(&mut info.views);
        info
    }

    /// Go back to `saved`, a clone of this one, keeping the module views built since.
    pub(crate) fn restore(&mut self, saved: Self) {
        let views = std::mem::take(&mut self.views);
        *self = saved;
        self.views = views;
    }
}

#[cfg(test)]
mod lifetime_tests {
    use super::*;

    #[test]
    fn expired_dependency_views_preserve_saved_metadata() {
        let mut expired = View::default();
        expired.aliases.insert(Name(1), vec![Name(2)]);
        let saved = expired.aliases.clone();
        let mut live = View::default();
        live.aliases.insert(Name(1), vec![Name(3)]);
        let mut views = Views {
            layers: vec![Some(Box::default()), Some(Box::new(expired)), Some(Box::new(live)), Some(Box::default()), Some(Box::default())],
            bases: FxHashMap::from_iter([(37, 1), (41, 2), (43, 3), (47, 4)]),
            readers: FxHashMap::from_iter([(10, 1), (11, 2), (12, 3)]),
            dependency_chains: vec![(1, [43].into()), (2, [43, 37].into()), (3, [43, 47, 41].into())],
            ..Views::default()
        };
        views.advance(10);
        assert!(views.bases.contains_key(&43));
        assert!(views.layers[4].is_none());
        views.advance(11);
        assert!(views.layers[3].is_none());
        assert!(views.bases.contains_key(&37));
        views.advance(12);
        assert!(!views.bases.contains_key(&37));
        assert!(views.layers[1].is_none());
        assert_eq!(views.layers[views.bases[&41]].as_ref().unwrap().aliases[&Name(1)], vec![Name(3)]);
        assert_eq!(saved[&Name(1)], vec![Name(2)]);
    }
}
