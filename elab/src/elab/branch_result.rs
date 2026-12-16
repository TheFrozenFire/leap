//! An elaborated declaration transported back to the command thread.
use super::Elab;
use super::decl::{DeclKind, Elaborated, PreDefGroup, PreDefRealization};
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};
use crate::core::Core;
use crate::env::{Block, Hints, Store};
use crate::modules::Exported;
use crate::name::Name;
use crate::record::{Record, RecordLayer};
use crate::syntax::Syntax;
use std::rc::Rc;

/// The native realization memo a proof reads at its signature. Names and records are rebuilt in the worker store;
/// no command-thread name index or `Rc` allocation crosses the thread boundary. Held realizations and owner-indexed
/// entries require a separate packet, so a signature containing either cannot use this packet.
pub(super) struct BranchRealizationMemo {
    names: BranchTerms,
    entries: Vec<(u32, Vec<u32>, Vec<(bool, serde_json::Value)>)>,
    realized: Vec<u32>,
    enabled: Vec<(u32, usize)>,
    async_realized: Vec<u32>,
    branch_realized: Vec<u32>,
    dropped: Vec<u32>,
    branch_only: Vec<u32>,
    private: Vec<u32>,
    branch_decls: Vec<u32>,
    superseded: Vec<u32>,
    unsafe_cliques: Vec<u32>,
    replayed: Vec<u32>,
    proof_branches: Vec<(u32, Vec<u32>)>,
    realized_for: Vec<(u32, Vec<(bool, u32, bool)>)>,
    realizations_of: Vec<(u32, Vec<u32>)>,
    realizations_off: Vec<(u32, Vec<u32>)>,
    realization_barriers: Vec<Vec<u32>>,
}

impl BranchRealizationMemo {
    pub(super) fn capture(e: &Elab<crate::meta::Meta>) -> Result<Self, String> {
        if !e.held_realizations.is_empty() {
            return Err("proof signature has held_realizations outside the memo packet".into());
        }
        if !e.realized_undo.is_empty() {
            return Err("proof signature has realized_undo outside the memo packet".into());
        }
        if !e.realizing.is_empty() {
            return Err("proof signature has active realizing frame outside the memo packet".into());
        }
        let mut roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut name = |n: Name| {
            let index = roots.names.len() as u32;
            roots.names.push(n);
            index
        };
        let entries = e.realized_by.iter().map(|(&key, realization)| {
            let records = realization.records.iter().map(|entry| {
                let (installed, record) = match entry {
                    super::RealizationRecord::Installed(record) => (true, record),
                    super::RealizationRecord::Pending(record) => (false, record),
                };
                (installed, record.to_json(&e.m.st.names))
            }).collect();
            (name(key), realization.consts.iter().copied().map(&mut name).collect(), records)
        }).collect();
        let realized = e.realized_consts.iter().copied().map(&mut name).collect();
        let enabled = e.realizations_enabled.iter().map(|(&n, &v)| (name(n), v)).collect();
        let async_realized = e.async_realized.iter().copied().map(&mut name).collect();
        let branch_realized = e.branch_realized.iter().copied().map(&mut name).collect();
        let dropped = e.dropped_realized.iter().copied().map(&mut name).collect();
        let branch_only = e.branch_only_realized.iter().copied().map(&mut name).collect();
        let private = e.private_realizations.iter().copied().map(&mut name).collect();
        let branch_decls = e.branch_decls.iter().copied().map(&mut name).collect();
        let superseded = e.superseded.iter().copied().map(&mut name).collect();
        let unsafe_cliques = e.unsafe_cliques.iter().copied().map(&mut name).collect();
        let replayed = e.replayed.iter().copied().map(&mut name).collect();
        let proof_branches = e.proof_branches.iter().map(|(&key, made)|
            (name(key), made.iter().copied().map(&mut name).collect())).collect();
        let realized_for = e.realized_for.iter().map(|(&n, owners)| {
            let mapped = owners.iter().map(|&(inst, owner)| (inst.is_some(), name(owner.name), owner.installation.is_some())).collect();
            (name(n), mapped)
        }).collect();
        let realizations_of = e.realizations_of.iter().map(|(&owner, owned)|
            (name(owner), owned.iter().copied().map(&mut name).collect())).collect();
        let realizations_off = e.realizations_off.iter().map(|(&decl, off)|
            (name(decl), off.iter().copied().map(&mut name).collect())).collect();
        let realization_barriers = e.realization_barriers.iter().map(|bar|
            bar.iter().copied().map(&mut name).collect()).collect();
        Ok(Self {
            names: BranchTerms::capture(&e.m.st, &roots), entries, realized, enabled,
            async_realized, branch_realized, dropped, branch_only, private,
            branch_decls, superseded, unsafe_cliques, replayed, proof_branches,
            realized_for, realizations_of, realizations_off, realization_barriers,
        })
    }

    pub(super) fn install(mut self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        assert!(e.realized_by.is_empty() && e.realized_consts.is_empty(), "proof worker needs a fresh realization memo");
        let names = self.names.replay(&mut e.m.st).names;
        let at = |i: u32| names[i as usize];
        for (key, consts, records) in self.entries {
            let records = records.into_iter().map(|(installed, value)| {
                Record::from_value(&mut e.m.st.names, &value).map(|record| {
                    if installed { super::RealizationRecord::Installed(record) }
                    else { super::RealizationRecord::Pending(record) }
                })
            }).collect::<Result<Vec<_>, _>>()?;
            e.realized_by.insert(at(key), super::Realization {
                consts: consts.into_iter().map(at).collect(), records: records.into(),
            });
        }
        e.realized_consts.extend(self.realized.into_iter().map(at));
        e.realizations_enabled.extend(self.enabled.into_iter().map(|(n, v)| (at(n), v)));
        e.async_realized.extend(self.async_realized.into_iter().map(at));
        e.branch_realized.extend(self.branch_realized.into_iter().map(at));
        e.dropped_realized.extend(self.dropped.into_iter().map(at));
        e.branch_only_realized.extend(self.branch_only.into_iter().map(at));
        e.private_realizations.extend(self.private.into_iter().map(at));
        e.branch_decls.extend(self.branch_decls.into_iter().map(at));
        e.superseded.extend(self.superseded.into_iter().map(at));
        e.unsafe_cliques.extend(self.unsafe_cliques.into_iter().map(at));
        e.replayed.extend(self.replayed.into_iter().map(at));
        e.proof_branches.extend(self.proof_branches.into_iter().map(|(key, made)|
            (at(key), made.into_iter().map(at).collect())));
        for (n_idx, owners) in self.realized_for {
            let n = at(n_idx);
            let mapped = owners.into_iter().map(|(has_inst, owner_idx, owner_has_inst)| {
                let owner_name = at(owner_idx);
                let inst = has_inst.then(|| e.m.env.index_of(n)).flatten();
                let owner_inst = owner_has_inst.then(|| e.m.branch_installation(owner_name)).flatten();
                (inst, super::RealizationOwner { name: owner_name, installation: owner_inst })
            }).collect();
            e.realized_for.insert(n, mapped);
        }
        e.realization_owners_generation += 1;
        for (owner_idx, owned) in self.realizations_of {
            e.realizations_of.insert(at(owner_idx), owned.into_iter().map(at).collect());
        }
        for (decl_idx, off) in self.realizations_off {
            e.realizations_off.insert(at(decl_idx), std::rc::Rc::new(off.into_iter().map(at).collect()));
        }
        for bar in self.realization_barriers {
            e.realization_barriers.push(std::rc::Rc::new(bar.into_iter().map(at).collect()));
        }
        Ok(())
    }
}

enum BranchBlock {
    Alone,
    Mutual(Vec<u32>),
}

enum BranchRealization {
    SaveOptions(u32),
    Enable(u32),
}

struct BranchGroup {
    members: Vec<(u32, Vec<BranchSyntax>)>,
    docs: Vec<(u32, BranchSyntax, BranchSyntax)>,
    realizations: Vec<BranchRealization>,
    recursive: bool,
    packed: Option<u32>,
    from_unary: bool,
    compile_end: usize,
}

/// The declaration and its pre-definition groups, with no worker-local handles or `Rc` nodes.
pub(super) struct BranchElaborated {
    terms: BranchTerms,
    all: BranchBlock,
    lparam_count: usize,
    kind: DeclKind,
    aux_before: usize,
    hints: Option<Hints>,
    exported: Exported,
    groups: Vec<BranchGroup>,
}

/// Published constants and extension records that a worker applies in module order.
struct BranchWfEqn {
    key: u32,
    lparams: Vec<u32>,
    ty: u32,
    value: u32,
    decl_names: Vec<u32>,
    non_rec: u32,
    num_fixed: u32,
    perms: Vec<Vec<Option<u32>>>,
    rev_deps: Vec<Vec<Vec<u32>>>,
    module: u32,
}

struct BranchStructuralEqn {
    key: u32,
    lparams: Vec<u32>,
    ty: u32,
    value: u32,
    decl_names: Vec<u32>,
    rec_arg_pos: u32,
    num_fixed: u32,
    perms: Vec<Vec<Option<u32>>>,
    rev_deps: Vec<Vec<Vec<u32>>>,
    module: u32,
}

pub(super) struct BranchModuleDelta {
    constants: Vec<u8>,
    module_count: usize,
    exports: Vec<Exported>,
    records: Vec<(RecordLayer, serde_json::Value)>,
    native_lists: BranchNativeLists,
    recursion: serde_json::Value,
    eqn_terms: BranchTerms,
    wf_eqns: Vec<BranchWfEqn>,
    structural_eqns: Vec<BranchStructuralEqn>,
    aux_matchers: Vec<(u32, u32, u32, Vec<u32>, Vec<crate::info::AltInfo>, Option<u32>, Vec<Option<u32>>, Vec<(u32, Vec<u32>)>)>,
    aux_reds: Vec<(u32, crate::info::Red)>,
}

/// Module-local entries that Lean extension records do not reconstruct in the native elaborator.
pub(super) struct BranchNativeLists {
    terms: BranchTerms,
    matcher_kinds: Vec<BranchMatcherKind>,
    aux_flags: Vec<(bool, bool)>,
    eqn_owners: usize,
}

enum BranchMatcherKind {
    Matcher(bool),
    SparseCasesOn(bool),
    Replay,
}

impl BranchNativeLists {
    fn capture(st: &Store, matchers: &[super::matcher::ModuleMatcher], aux: &[super::AuxLemma],
        eqn_thm_owner: &im::HashMap<Name, Name>) -> Self {
        use super::matcher::ModuleMatcherKind;
        let roots = TermRoots {
            names: matchers.iter().map(|entry| entry.name)
                .chain(aux.iter().map(|entry| entry.name))
                .chain(eqn_thm_owner.iter().flat_map(|(&theorem, &owner)| [theorem, owner])).collect(),
            levels: Vec::new(),
            exprs: matchers.iter().filter_map(|entry| match entry.kind {
                ModuleMatcherKind::Matcher(key, _) => Some(key),
                ModuleMatcherKind::SparseCasesOn { .. } | ModuleMatcherKind::Replay => None,
            }).collect(),
        };
        Self {
            terms: BranchTerms::capture(st, &roots),
            matcher_kinds: matchers.iter().map(|entry| match entry.kind {
                ModuleMatcherKind::Matcher(_, compile) => BranchMatcherKind::Matcher(compile),
                ModuleMatcherKind::SparseCasesOn { private } => BranchMatcherKind::SparseCasesOn(private),
                ModuleMatcherKind::Replay => BranchMatcherKind::Replay,
            }).collect(),
            aux_flags: aux.iter().map(|entry| (entry.private, entry.defeq)).collect(),
            eqn_owners: eqn_thm_owner.len(),
        }
    }

    fn install(self, e: &mut Elab<crate::meta::Meta>) {
        use super::matcher::ModuleMatcherKind;
        assert!(e.module_matchers.is_empty() && e.module_aux_lemmas.is_empty(), "proof worker needs fresh module lists");
        let roots = self.terms.replay(&mut e.m.st);
        let mut names = roots.names.into_iter();
        let mut keys = roots.exprs.into_iter();
        for kind in self.matcher_kinds {
            let kind = match kind {
                BranchMatcherKind::Matcher(compile) => ModuleMatcherKind::Matcher(keys.next().expect("matcher key"), compile),
                BranchMatcherKind::SparseCasesOn(private) => ModuleMatcherKind::SparseCasesOn { private },
                BranchMatcherKind::Replay => ModuleMatcherKind::Replay,
            };
            e.module_matchers.push(super::matcher::ModuleMatcher {
                name: names.next().expect("matcher name"),
                kind,
            });
        }
        for (private, defeq) in self.aux_flags {
            e.module_aux_lemmas.push(super::AuxLemma {
                name: names.next().expect("auxiliary lemma name"), private, defeq,
            });
        }
        assert!(e.eqn_thm_owner.is_empty(), "proof worker needs fresh equation owners");
        for _ in 0..self.eqn_owners {
            let theorem = names.next().expect("equation theorem name");
            let owner = names.next().expect("equation owner name");
            e.eqn_thm_owner.insert(theorem, owner);
        }
        assert!(names.next().is_none() && keys.next().is_none(), "module list packet has no unused roots");
    }
}

impl BranchModuleDelta {
    /// Freeze the module additions visible at the signature of an asynchronous proof.
    pub(super) fn at_signature(e: &Elab<crate::meta::Meta>) -> Self {
        let m = &e.m;
        let modules = m.modules.as_ref().expect("proof branch outside a module");
        let current = modules.current.expect("proof branch outside a module");
        let constants = modules.constants(current)
            .filter(|&i| i >= m.env().imported_len() && i < m.env().len())
            .filter_map(|i| {
                let c = m.env().at(m.st_ref(), i);
                (m.branch_installation(c.name) == Some(i as u32) && m.sees_name_in_view(c.name))
                    .then(|| (c.clone(), modules.exported_form(current, i).expect("module constant export")))
            })
            .collect::<Vec<_>>();
        let records = e.module_records.iter()
            .map(|record| (crate::record::MODULE_LAYER, record.clone()))
            .chain(e.effects.entries.visible_tagged().map(|(layer, record)| (layer, record.clone())))
            .chain(e.new_entries.visible_tagged().map(|(layer, record)| (layer, record.clone())))
            .collect::<Vec<_>>();
        let aux = m.aux.entries().map(|(c, export)| (c.clone(), export)).collect::<Vec<_>>();
        let mut delta = Self::capture_with_aux(&m.st, &constants, &aux, &records,
            &e.module_matchers, &e.module_aux_lemmas, &e.eqn_thm_owner);
        delta.recursion = e.recursion_json(m.env().imported_len());
        let mut eqn_roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut add_name = |n: Name| { let i = eqn_roots.names.len() as u32; eqn_roots.names.push(n); i };
        let mut add_expr = |x: crate::expr::Expr| { let i = eqn_roots.exprs.len() as u32; eqn_roots.exprs.push(x); i };
        let mut wf_eqns = Vec::new();
        for (&k, info) in m.env().wf.iter() {
            if info.module == current {
                wf_eqns.push(BranchWfEqn {
                    key: add_name(k),
                    lparams: info.lparams.iter().copied().map(&mut add_name).collect(),
                    ty: add_expr(info.ty),
                    value: add_expr(info.value),
                    decl_names: info.decl_names.iter().copied().map(&mut add_name).collect(),
                    non_rec: add_name(info.non_rec),
                    num_fixed: info.num_fixed,
                    perms: info.perms.clone(),
                    rev_deps: info.rev_deps.clone(),
                    module: info.module,
                });
            }
        }
        let mut structural_eqns = Vec::new();
        for (&k, info) in m.env().structural.iter() {
            if info.module == current {
                structural_eqns.push(BranchStructuralEqn {
                    key: add_name(k),
                    lparams: info.lparams.iter().copied().map(&mut add_name).collect(),
                    ty: add_expr(info.ty),
                    value: add_expr(info.value),
                    decl_names: info.decl_names.iter().copied().map(&mut add_name).collect(),
                    rec_arg_pos: info.rec_arg_pos,
                    num_fixed: info.num_fixed,
                    perms: info.perms.clone(),
                    rev_deps: info.rev_deps.clone(),
                    module: info.module,
                });
            }
        }
        let mut aux_matchers = Vec::new();
        let mut aux_reds = Vec::new();
        for (c, _) in &aux {
            if let Some(mi) = m.info.matchers.get(&c.name) {
                let discr_hnames = mi.discr_hnames.iter().map(|h| h.map(&mut add_name)).collect();
                aux_matchers.push((
                    add_name(c.name),
                    mi.num_params,
                    mi.num_discrs,
                    mi.alt_num_params.clone(),
                    mi.alt_infos.clone(),
                    mi.uelim_pos,
                    discr_hnames,
                    mi.overlaps.clone(),
                ));
            }
            if let Some(&r) = m.info.red.get(&c.name) {
                aux_reds.push((add_name(c.name), r));
            }
        }
        delta.eqn_terms = BranchTerms::capture(&m.st, &eqn_roots);
        delta.wf_eqns = wf_eqns;
        delta.structural_eqns = structural_eqns;
        delta.aux_matchers = aux_matchers;
        delta.aux_reds = aux_reds;
        delta
    }

    /// Install the selected module additions in a worker opened on the same imported snapshot.
    pub(super) fn install(mut self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        let cur_consts = e.m.modules.as_ref().and_then(|md| md.current.map(|c| md.constants(c).count())).unwrap_or(0);
        assert_eq!(cur_consts, 0, "proof worker needs a fresh module view");
        assert!(e.m.aux.is_empty() && e.module_records.is_empty(), "proof worker needs a fresh declaration view");
        let module_count = self.module_count;
        let eqn_terms = std::mem::replace(&mut self.eqn_terms, BranchTerms::capture(&e.m.st, &TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() }));
        let wf_eqns = std::mem::take(&mut self.wf_eqns);
        let structural_eqns = std::mem::take(&mut self.structural_eqns);
        let aux_matchers = std::mem::take(&mut self.aux_matchers);
        let aux_reds = std::mem::take(&mut self.aux_reds);
        let (constants, records, native_lists, recursion) = self.replay(&mut e.m.st)?;
        for (i, (constant, export)) in constants.into_iter().enumerate() {
            if i < module_count {
                e.m.add_const(constant, export);
            } else {
                e.m.aux.push(constant, export);
            }
        }
        if !wf_eqns.is_empty() || !structural_eqns.is_empty() || !aux_matchers.is_empty() || !aux_reds.is_empty() {
            let eq = eqn_terms.replay(&mut e.m.st);
            let nm = |i: u32| eq.names[i as usize];
            let ex = |i: u32| eq.exprs[i as usize];
            if !wf_eqns.is_empty() {
                let wf = &mut *e.m.env.wf;
                for w in wf_eqns {
                    wf.insert(nm(w.key), crate::env::WfEqnInfo {
                        lparams: w.lparams.into_iter().map(nm).collect(),
                        ty: ex(w.ty),
                        value: ex(w.value),
                        decl_names: w.decl_names.into_iter().map(nm).collect(),
                        non_rec: nm(w.non_rec),
                        num_fixed: w.num_fixed,
                        perms: w.perms,
                        rev_deps: w.rev_deps,
                        module: w.module,
                    });
                }
            }
            if !structural_eqns.is_empty() {
                let st_map = &mut *e.m.env.structural;
                for s_eq in structural_eqns {
                    st_map.insert(nm(s_eq.key), crate::env::StructuralEqnInfo {
                        lparams: s_eq.lparams.into_iter().map(nm).collect(),
                        ty: ex(s_eq.ty),
                        value: ex(s_eq.value),
                        decl_names: s_eq.decl_names.into_iter().map(nm).collect(),
                        rec_arg_pos: s_eq.rec_arg_pos,
                        num_fixed: s_eq.num_fixed,
                        perms: s_eq.perms,
                        rev_deps: s_eq.rev_deps,
                        module: s_eq.module,
                    });
                }
            }
            for (name_i, num_params, num_discrs, alt_num_params, alt_infos, uelim_pos, discr_hnames, overlaps) in aux_matchers {
                e.m.info.matchers.insert(nm(name_i), crate::info::MatcherInfo {
                    num_params,
                    num_discrs,
                    alt_num_params,
                    alt_infos,
                    uelim_pos,
                    discr_hnames: discr_hnames.into_iter().map(|h| h.map(nm)).collect(),
                    overlaps,
                });
            }
            for (name_i, r) in aux_reds {
                e.m.info.red.insert(nm(name_i), r);
            }
        }
        // The worker starts at this environment. Its preceding layers cannot be selected by the proof, so their
        // visible records form its module baseline; the proof's own records take fresh layers after this point.
        for (_, record) in records {
            if matches!(record, Record::GrindEmatch { .. } | Record::Simproc { .. }) {
                e.m.add_held_entry(&record);
            } else {
                e.m.add_entry(&record);
            }
            e.module_records.push(record);
        }
        native_lists.install(e);
        e.restore_recursion(&recursion);
        Ok(())
    }

    pub(super) fn capture(
        st: &Store,
        constants: &[(crate::env::Const, Exported)],
        records: &[(RecordLayer, Record)],
    ) -> Self {
        Self::capture_with_aux(st, constants, &[], records, &[], &[], &im::HashMap::new())
    }

    fn capture_with_aux(
        st: &Store,
        constants: &[(crate::env::Const, Exported)],
        aux: &[(crate::env::Const, Exported)],
        records: &[(RecordLayer, Record)],
        matchers: &[super::matcher::ModuleMatcher],
        aux_lemmas: &[super::AuxLemma],
        eqn_thm_owner: &im::HashMap<Name, Name>,
    ) -> Self {
        let wire = crate::build::write::Writer::transport(
            st,
            &constants.iter().chain(aux).map(|(c, _)| c).collect::<Vec<_>>(),
        );
        Self {
            constants: wire,
            module_count: constants.len(),
            exports: constants.iter().chain(aux).map(|(_, export)| *export).collect(),
            records: records
                .iter()
                .map(|(layer, record)| (*layer, record.to_json(&st.names)))
                .collect(),
            native_lists: BranchNativeLists::capture(st, matchers, aux_lemmas, eqn_thm_owner),
            recursion: serde_json::Value::Array(Vec::new()),
            eqn_terms: BranchTerms::capture(st, &TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() }),
            wf_eqns: Vec::new(),
            structural_eqns: Vec::new(),
            aux_matchers: Vec::new(),
            aux_reds: Vec::new(),
        }
    }

    pub(super) fn replay(
        self,
        st: &mut Store,
    ) -> Result<
        (
            Vec<(crate::env::Const, Exported)>,
            Vec<(RecordLayer, Record)>,
            BranchNativeLists,
            serde_json::Value,
        ),
        String,
    > {
        let current = std::mem::replace(st, Store::empty());
        let (next, constants) = crate::ingest::read_module(current, &self.constants);
        *st = next;
        assert_eq!(
            constants.len(),
            self.exports.len(),
            "module delta's constant exports"
        );
        let constants = constants.into_iter().zip(self.exports).collect();
        let records = self
            .records
            .into_iter()
            .map(|(layer, value)| {
                Record::from_value(&mut st.names, &value).map(|record| (layer, record))
            })
            .collect::<Result<_, _>>()?;
        Ok((constants, records, self.native_lists, self.recursion))
    }
}

impl BranchElaborated {
    pub(super) fn capture(result: Elaborated, st: &Store, source: &Rc<str>) -> Self {
        let Elaborated {
            all,
            lparams,
            ty,
            value,
            kind,
            aux_before,
            hints,
            exported,
            groups,
        } = result;
        let mut roots = TermRoots {
            names: lparams,
            levels: Vec::new(),
            exprs: vec![ty, value],
        };
        let lparam_count = roots.names.len();
        let mut name = |n: Name| {
            let index = roots.names.len() as u32;
            roots.names.push(n);
            index
        };
        let all = match all {
            Block::Alone => BranchBlock::Alone,
            Block::Mutual(members) => {
                BranchBlock::Mutual(members.into_iter().map(&mut name).collect())
            }
        };
        let syntax = |s: &Syntax| BranchSyntax::capture(s, st, source);
        let groups = groups
            .into_iter()
            .map(|group| BranchGroup {
                members: group
                    .members
                    .into_iter()
                    .map(|(n, syntaxes)| (name(n), syntaxes.iter().map(syntax).collect()))
                    .collect(),
                docs: group
                    .docs
                    .into_iter()
                    .map(|(n, doc, binders)| (name(n), syntax(&doc), syntax(&binders)))
                    .collect(),
                realizations: group
                    .realizations
                    .into_iter()
                    .map(|entry| match entry {
                        PreDefRealization::SaveOptions(n) => {
                            BranchRealization::SaveOptions(name(n))
                        }
                        PreDefRealization::Enable(n) => BranchRealization::Enable(name(n)),
                    })
                    .collect(),
                recursive: group.recursive,
                packed: group.packed.map(&mut name),
                from_unary: group.from_unary,
                compile_end: group.compile_end,
            })
            .collect();
        let terms = BranchTerms::capture(st, &roots);
        Self {
            terms,
            all,
            lparam_count,
            kind,
            aux_before,
            hints,
            exported,
            groups,
        }
    }

    pub(super) fn replay(self, st: &mut Store) -> Elaborated {
        let roots = self.terms.replay(st);
        let names = roots.names;
        let mut exprs = roots.exprs.into_iter();
        let ty = exprs.next().expect("proof type");
        let value = exprs.next().expect("proof value");
        let all = match self.all {
            BranchBlock::Alone => Block::Alone,
            BranchBlock::Mutual(members) => {
                Block::Mutual(members.into_iter().map(|i| names[i as usize]).collect())
            }
        };
        let groups = self
            .groups
            .into_iter()
            .map(|group| PreDefGroup {
                members: group
                    .members
                    .into_iter()
                    .map(|(n, syntaxes)| {
                        (
                            names[n as usize],
                            syntaxes.into_iter().map(|s| s.replay(st)).collect(),
                        )
                    })
                    .collect(),
                docs: group
                    .docs
                    .into_iter()
                    .map(|(n, doc, binders)| {
                        (names[n as usize], doc.replay(st), binders.replay(st))
                    })
                    .collect(),
                realizations: group
                    .realizations
                    .into_iter()
                    .map(|entry| match entry {
                        BranchRealization::SaveOptions(n) => {
                            PreDefRealization::SaveOptions(names[n as usize])
                        }
                        BranchRealization::Enable(n) => {
                            PreDefRealization::Enable(names[n as usize])
                        }
                    })
                    .collect(),
                recursive: group.recursive,
                packed: group.packed.map(|i| names[i as usize]),
                from_unary: group.from_unary,
                compile_end: group.compile_end,
            })
            .collect();
        Elaborated {
            all,
            lparams: names[..self.lparam_count].to_vec(),
            ty,
            value,
            kind: self.kind,
            aux_before: self.aux_before,
            hints: self.hints,
            exported: self.exported,
            groups,
        }
    }
}

/// Command-thread watermarks for O(delta) permanent module step capture.
#[derive(Default)]
pub(super) struct BranchModuleWatermark {
    next_env_idx: usize,
    module_records: usize,
    module_matchers: usize,
    module_aux_lemmas: usize,
    seen_eqn_owners: rustc_hash::FxHashSet<Name>,
    seen_wf: rustc_hash::FxHashSet<Name>,
    seen_structural: rustc_hash::FxHashSet<Name>,
    recursion_json: Option<serde_json::Value>,
}

/// Pending watermark updates committed only after the full step capture succeeds.
pub(super) struct BranchModuleWatermarkUpdate {
    next_env_idx: usize,
    module_records: usize,
    module_matchers: usize,
    module_aux_lemmas: usize,
    new_eqn_owners: Vec<Name>,
    new_wf: Vec<Name>,
    new_structural: Vec<Name>,
    new_recursion: Option<serde_json::Value>,
}

impl BranchModuleWatermark {
    pub(super) fn apply(&mut self, u: BranchModuleWatermarkUpdate) {
        self.next_env_idx = u.next_env_idx;
        self.module_records = u.module_records;
        self.module_matchers = u.module_matchers;
        self.module_aux_lemmas = u.module_aux_lemmas;
        self.seen_eqn_owners.extend(u.new_eqn_owners);
        self.seen_wf.extend(u.new_wf);
        self.seen_structural.extend(u.new_structural);
        if let Some(rec) = u.new_recursion {
            self.recursion_json = Some(rec);
        }
    }
}

/// Strictly monotonic permanent module additions between two checkpoints.
pub(super) struct BranchModuleStep {
    constants: Vec<u8>,
    exports: Vec<Exported>,
    records: Vec<serde_json::Value>,
    native_terms: BranchTerms,
    matcher_kinds: Vec<BranchMatcherKind>,
    aux_flags: Vec<(bool, bool)>,
    eqn_owners: usize,
    recursion: Option<serde_json::Value>,
    eqn_terms: BranchTerms,
    wf_eqns: Vec<BranchWfEqn>,
    structural_eqns: Vec<BranchStructuralEqn>,
}

impl BranchModuleStep {
    pub(super) fn capture_incremental(
        e: &Elab<crate::meta::Meta>,
        wm: &BranchModuleWatermark,
    ) -> Result<(Self, BranchModuleWatermarkUpdate), String> {
        let m = &e.m;
        let modules = m.modules.as_ref().expect("proof branch outside a module");
        let current = modules.current.expect("proof branch outside a module");
        let env_len = m.env().len();
        let imported = m.env().imported_len();
        let start_idx = wm.next_env_idx.max(imported);
        if env_len < wm.next_env_idx
            || e.module_records.len() < wm.module_records
            || e.module_matchers.len() < wm.module_matchers
            || e.module_aux_lemmas.len() < wm.module_aux_lemmas
        {
            return Err("proof module state shrank since previous checkpoint".into());
        }
        let mut consts = Vec::new();
        let mut exports = Vec::new();
        for i in modules.constants(current) {
            if i >= start_idx && i < env_len {
                let c = m.env().at(m.st_ref(), i);
                if m.branch_installation(c.name) == Some(i as u32) && m.sees_name_in_view(c.name) {
                    consts.push(c.clone());
                    exports.push(modules.exported_form(current, i).expect("module constant export"));
                }
            }
        }
        let constants = if consts.is_empty() {
            Vec::new()
        } else {
            let refs: Vec<&crate::env::Const> = consts.iter().collect();
            crate::build::write::Writer::transport(&m.st, &refs)
        };
        let records: Vec<serde_json::Value> = e.module_records[wm.module_records..]
            .iter()
            .map(|r| r.to_json(&m.st.names))
            .collect();

        use super::matcher::ModuleMatcherKind;
        let new_matchers = &e.module_matchers[wm.module_matchers..];
        let new_aux = &e.module_aux_lemmas[wm.module_aux_lemmas..];
        let mut new_eqn_owner_pairs = Vec::new();
        let mut new_eqn_owners = Vec::new();
        for (&thm, &owner) in &e.eqn_thm_owner {
            if !wm.seen_eqn_owners.contains(&thm) {
                new_eqn_owner_pairs.push((thm, owner));
                new_eqn_owners.push(thm);
            }
        }
        let native_roots = TermRoots {
            names: new_matchers.iter().map(|entry| entry.name)
                .chain(new_aux.iter().map(|entry| entry.name))
                .chain(new_eqn_owner_pairs.iter().flat_map(|&(t, o)| [t, o]))
                .collect(),
            levels: Vec::new(),
            exprs: new_matchers.iter().filter_map(|entry| match entry.kind {
                ModuleMatcherKind::Matcher(key, _) => Some(key),
                ModuleMatcherKind::SparseCasesOn { .. } | ModuleMatcherKind::Replay => None,
            }).collect(),
        };
        let native_terms = BranchTerms::capture(&m.st, &native_roots);
        let matcher_kinds = new_matchers.iter().map(|entry| match entry.kind {
            ModuleMatcherKind::Matcher(_, compile) => BranchMatcherKind::Matcher(compile),
            ModuleMatcherKind::SparseCasesOn { private } => BranchMatcherKind::SparseCasesOn(private),
            ModuleMatcherKind::Replay => BranchMatcherKind::Replay,
        }).collect();
        let aux_flags = new_aux.iter().map(|entry| (entry.private, entry.defeq)).collect();

        let has_non_thm = consts.iter().any(|c| !matches!(c.kind, crate::env::Kind::Thm { .. }));
        let rec_now = if has_non_thm || wm.recursion_json.is_none() {
            let r = e.recursion_json(imported);
            if wm.recursion_json.as_ref() == Some(&r) { None } else { Some(r) }
        } else {
            None
        };

        let mut eqn_roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut add_name = |n: Name| { let i = eqn_roots.names.len() as u32; eqn_roots.names.push(n); i };
        let mut add_expr = |x: crate::expr::Expr| { let i = eqn_roots.exprs.len() as u32; eqn_roots.exprs.push(x); i };
        let mut wf_eqns = Vec::new();
        let mut new_wf = Vec::new();
        for (&k, info) in m.env().wf.iter() {
            if info.module == current && !wm.seen_wf.contains(&k) {
                new_wf.push(k);
                wf_eqns.push(BranchWfEqn {
                    key: add_name(k),
                    lparams: info.lparams.iter().copied().map(&mut add_name).collect(),
                    ty: add_expr(info.ty),
                    value: add_expr(info.value),
                    decl_names: info.decl_names.iter().copied().map(&mut add_name).collect(),
                    non_rec: add_name(info.non_rec),
                    num_fixed: info.num_fixed,
                    perms: info.perms.clone(),
                    rev_deps: info.rev_deps.clone(),
                    module: info.module,
                });
            }
        }
        let mut structural_eqns = Vec::new();
        let mut new_structural = Vec::new();
        for (&k, info) in m.env().structural.iter() {
            if info.module == current && !wm.seen_structural.contains(&k) {
                new_structural.push(k);
                structural_eqns.push(BranchStructuralEqn {
                    key: add_name(k),
                    lparams: info.lparams.iter().copied().map(&mut add_name).collect(),
                    ty: add_expr(info.ty),
                    value: add_expr(info.value),
                    decl_names: info.decl_names.iter().copied().map(&mut add_name).collect(),
                    rec_arg_pos: info.rec_arg_pos,
                    num_fixed: info.num_fixed,
                    perms: info.perms.clone(),
                    rev_deps: info.rev_deps.clone(),
                    module: info.module,
                });
            }
        }
        let eqn_terms = BranchTerms::capture(&m.st, &eqn_roots);
        let update = BranchModuleWatermarkUpdate {
            next_env_idx: env_len,
            module_records: e.module_records.len(),
            module_matchers: e.module_matchers.len(),
            module_aux_lemmas: e.module_aux_lemmas.len(),
            new_eqn_owners,
            new_wf,
            new_structural,
            new_recursion: rec_now.clone(),
        };
        Ok((Self {
            constants,
            exports,
            records,
            native_terms,
            matcher_kinds,
            aux_flags,
            eqn_owners: new_eqn_owner_pairs.len(),
            recursion: rec_now,
            eqn_terms,
            wf_eqns,
            structural_eqns,
        }, update))
    }

    pub(super) fn install_permanent(&self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        if !self.constants.is_empty() {
            let current = std::mem::replace(&mut e.m.st, Store::empty());
            let (next, constants) = crate::ingest::read_module(current, &self.constants);
            e.m.st = next;
            assert_eq!(constants.len(), self.exports.len(), "module step constant exports");
            for (c, &export) in constants.into_iter().zip(&self.exports) {
                e.m.add_const(c, export);
            }
        }
        if !self.wf_eqns.is_empty() || !self.structural_eqns.is_empty() {
            let eq = self.eqn_terms.replay_ref(&mut e.m.st);
            let nm = |i: u32| eq.names[i as usize];
            let ex = |i: u32| eq.exprs[i as usize];
            if !self.wf_eqns.is_empty() {
                let wf = &mut *e.m.env.wf;
                for w in &self.wf_eqns {
                    wf.insert(nm(w.key), crate::env::WfEqnInfo {
                        lparams: w.lparams.iter().copied().map(nm).collect(),
                        ty: ex(w.ty),
                        value: ex(w.value),
                        decl_names: w.decl_names.iter().copied().map(nm).collect(),
                        non_rec: nm(w.non_rec),
                        num_fixed: w.num_fixed,
                        perms: w.perms.clone(),
                        rev_deps: w.rev_deps.clone(),
                        module: w.module,
                    });
                }
            }
            if !self.structural_eqns.is_empty() {
                let st_map = &mut *e.m.env.structural;
                for s_eq in &self.structural_eqns {
                    st_map.insert(nm(s_eq.key), crate::env::StructuralEqnInfo {
                        lparams: s_eq.lparams.iter().copied().map(nm).collect(),
                        ty: ex(s_eq.ty),
                        value: ex(s_eq.value),
                        decl_names: s_eq.decl_names.iter().copied().map(nm).collect(),
                        rec_arg_pos: s_eq.rec_arg_pos,
                        num_fixed: s_eq.num_fixed,
                        perms: s_eq.perms.clone(),
                        rev_deps: s_eq.rev_deps.clone(),
                        module: s_eq.module,
                    });
                }
            }
        }
        for value in &self.records {
            let record = Record::from_value(&mut e.m.st.names, value)?;
            if matches!(record, Record::GrindEmatch { .. } | Record::Simproc { .. }) {
                e.m.add_held_entry(&record);
            } else {
                e.m.add_entry(&record);
            }
            e.module_records.push(record);
        }
        if !self.matcher_kinds.is_empty() || !self.aux_flags.is_empty() || self.eqn_owners > 0 {
            use super::matcher::ModuleMatcherKind;
            let roots = self.native_terms.replay_ref(&mut e.m.st);
            let mut names = roots.names.into_iter();
            let mut keys = roots.exprs.into_iter();
            for kind in &self.matcher_kinds {
                let kind = match *kind {
                    BranchMatcherKind::Matcher(compile) => ModuleMatcherKind::Matcher(keys.next().expect("matcher key"), compile),
                    BranchMatcherKind::SparseCasesOn(private) => ModuleMatcherKind::SparseCasesOn { private },
                    BranchMatcherKind::Replay => ModuleMatcherKind::Replay,
                };
                e.module_matchers.push(super::matcher::ModuleMatcher {
                    name: names.next().expect("matcher name"),
                    kind,
                });
            }
            for &(private, defeq) in &self.aux_flags {
                e.module_aux_lemmas.push(super::AuxLemma {
                    name: names.next().expect("auxiliary lemma name"),
                    private,
                    defeq,
                });
            }
            for _ in 0..self.eqn_owners {
                let thm = names.next().expect("equation theorem name");
                let owner = names.next().expect("equation owner name");
                e.eqn_thm_owner.insert(thm, owner);
            }
        }
        if let Some(recursion) = &self.recursion {
            e.restore_recursion(recursion);
        }
        Ok(())
    }
}

/// Intra-command unmerged header additions installed transiently inside `with_discarded_environment`.
pub(super) struct BranchTransientHeader {
    aux_bytes: Vec<u8>,
    aux_exports: Vec<Exported>,
    pending_records: Vec<serde_json::Value>,
    terms: BranchTerms,
    aux_matchers: Vec<(u32, u32, u32, Vec<u32>, Vec<crate::info::AltInfo>, Option<u32>, Vec<Option<u32>>, Vec<(u32, Vec<u32>)>)>,
    aux_reds: Vec<(u32, crate::info::Red)>,
}

impl BranchTransientHeader {
    pub(super) fn capture(e: &Elab<crate::meta::Meta>) -> Self {
        let m = &e.m;
        let aux: Vec<_> = m.aux.entries().map(|(c, export)| (c.clone(), export)).collect();
        let (aux_bytes, aux_exports) = if aux.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            let refs: Vec<&crate::env::Const> = aux.iter().map(|(c, _)| c).collect();
            let exports: Vec<Exported> = aux.iter().map(|(_, exp)| *exp).collect();
            (crate::build::write::Writer::transport(&m.st, &refs), exports)
        };
        let pending_records: Vec<serde_json::Value> = e.effects.entries.visible_tagged()
            .chain(e.new_entries.visible_tagged())
            .map(|(_, record)| record.to_json(&m.st.names))
            .collect();
        let mut roots = TermRoots { names: Vec::new(), levels: Vec::new(), exprs: Vec::new() };
        let mut add_name = |n: Name| { let i = roots.names.len() as u32; roots.names.push(n); i };
        let mut aux_matchers = Vec::new();
        let mut aux_reds = Vec::new();
        for (c, _) in &aux {
            if let Some(mi) = m.info.matchers.get(&c.name) {
                let discr_hnames = mi.discr_hnames.iter().map(|h| h.map(&mut add_name)).collect();
                aux_matchers.push((
                    add_name(c.name),
                    mi.num_params,
                    mi.num_discrs,
                    mi.alt_num_params.clone(),
                    mi.alt_infos.clone(),
                    mi.uelim_pos,
                    discr_hnames,
                    mi.overlaps.clone(),
                ));
            }
            if let Some(&r) = m.info.red.get(&c.name) {
                aux_reds.push((add_name(c.name), r));
            }
        }
        let terms = BranchTerms::capture(&m.st, &roots);
        Self { aux_bytes, aux_exports, pending_records, terms, aux_matchers, aux_reds }
    }

    pub(super) fn install_transient(self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        if !self.aux_bytes.is_empty() {
            let current = std::mem::replace(&mut e.m.st, Store::empty());
            let (next, constants) = crate::ingest::read_module(current, &self.aux_bytes);
            e.m.st = next;
            assert_eq!(constants.len(), self.aux_exports.len(), "transient aux constant exports");
            for (c, export) in constants.into_iter().zip(self.aux_exports) {
                e.m.aux.push(c, export);
            }
        }
        if !self.aux_matchers.is_empty() || !self.aux_reds.is_empty() {
            let roots = self.terms.replay(&mut e.m.st);
            let nm = |i: u32| roots.names[i as usize];
            for (name_i, num_params, num_discrs, alt_num_params, alt_infos, uelim_pos, discr_hnames, overlaps) in self.aux_matchers {
                e.m.info.matchers.insert(nm(name_i), crate::info::MatcherInfo {
                    num_params,
                    num_discrs,
                    alt_num_params,
                    alt_infos,
                    uelim_pos,
                    discr_hnames: discr_hnames.into_iter().map(|h| h.map(nm)).collect(),
                    overlaps,
                });
            }
            for (name_i, r) in self.aux_reds {
                e.m.info.red.insert(nm(name_i), r);
            }
        }
        for value in self.pending_records {
            let record = Record::from_value(&mut e.m.st.names, &value)?;
            if matches!(record, Record::GrindEmatch { .. } | Record::Simproc { .. }) {
                e.m.add_held_entry(&record);
            } else {
                e.m.add_entry(&record);
            }
            e.module_records.push(record);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind};
    use crate::expr::E;
    use crate::info::Info;
    use crate::record::Tag;

    #[test]
    fn realization_memo_crosses_a_worker_store() {
        use crate::elab::proof_worker::ProofWorker;
        fn assert_send<T: Send>() {}
        assert_send::<BranchRealizationMemo>();
        let mut main = Elab::new(crate::meta::Meta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
        let key = main.m.st.names.of("Proof.memo");
        let made = main.m.st.names.of("Proof.memo.eq_1");
        main.realized_by.insert(key, super::super::Realization {
            consts: vec![made].into(),
            records: vec![super::super::RealizationRecord::Installed(Record::Tag(Tag::Protected, made)),
                super::super::RealizationRecord::Pending(Record::Tag(Tag::Defeq, made))].into(),
        });
        main.realized_consts.insert(made);
        main.async_realized.insert(made);
        let packet = BranchRealizationMemo::capture(&main).unwrap();
        let worker = ProofWorker::start(|| Ok((Elab::new(crate::meta::Meta::new(
            Store::empty(), Env::new(Vec::new()), Info::default())), ()))).unwrap();
        worker.submit(move |e| {
            packet.install(e).unwrap();
            let key = e.m.st.names.of("Proof.memo");
            let made = e.m.st.names.of("Proof.memo.eq_1");
            let memo = &e.realized_by[&key];
            assert_eq!(&*memo.consts, &[made]);
            assert_eq!(memo.records.len(), 2);
            assert!(matches!(&memo.records[0], super::super::RealizationRecord::Installed(Record::Tag(Tag::Protected, n)) if *n == made));
            assert!(matches!(&memo.records[1], super::super::RealizationRecord::Pending(Record::Tag(Tag::Defeq, n)) if *n == made));
            assert!(e.realized_consts.contains(&made) && e.async_realized.contains(&made));
        }).unwrap().recv().unwrap();
    }

    #[test]
    fn proof_result_round_trip_between_stores() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchElaborated>();
        let mut source = Store::empty();
        let name = source.names.of("Proof.result");
        let u = source.names.of("u");
        let ty = source.mk(E::Nat(23));
        let value = source.mk(E::Nat(24));
        let result = Elaborated {
            all: Block::Mutual(vec![name]),
            lparams: vec![u],
            ty,
            value,
            kind: DeclKind::Theorem,
            aux_before: 1,
            hints: None,
            exported: Exported::Axiom,
            groups: vec![PreDefGroup {
                members: vec![(name, vec![Syntax::atom("member")])],
                docs: vec![(name, Syntax::atom("doc"), Syntax::atom("binder"))],
                realizations: vec![
                    PreDefRealization::SaveOptions(name),
                    PreDefRealization::Enable(name),
                ],
                recursive: true,
                packed: Some(name),
                from_unary: false,
                compile_end: 2,
            }],
        };
        let packet = BranchElaborated::capture(result, &source, &Rc::from(""));
        let mut target = Store::empty();
        target.names.of("unrelated.name");
        target.mk(E::Nat(1));
        let result = packet.replay(&mut target);
        assert_eq!(target.names.display(result.lparams[0]), "u");
        assert_eq!(target.get(result.ty), E::Nat(23));
        assert_eq!(target.get(result.value), E::Nat(24));
        assert_eq!(result.groups[0].members[0].1[0].atom_val(), Some("member"));
        assert_eq!(
            target.names.display(result.groups[0].packed.unwrap()),
            "Proof.result"
        );
    }

    #[test]
    fn module_delta_translates_constants_and_records() {
        fn assert_send<T: Send>() {}
        assert_send::<BranchModuleDelta>();
        let mut source = Store::empty();
        let name = source.names.of("Proof.helper");
        let ty = source.mk(E::Nat(25));
        let value = source.mk(E::Nat(26));
        let constant = Const {
            name,
            lparams: Vec::new(),
            ty,
            kind: Kind::Thm {
                value: value.into(),
                all: Block::Alone,
            },
            unsafe_: false,
        };
        let delta = BranchModuleDelta::capture(
            &source,
            &[(constant, Exported::Axiom)],
            &[(7, Record::Tag(Tag::Protected, name))],
        );
        let mut target = Store::empty();
        target.names.of("unrelated.name");
        let (constants, records, _, _) = delta.replay(&mut target).unwrap();
        assert_eq!(constants.len(), 1);
        assert_eq!(constants[0].1, Exported::Axiom);
        assert_eq!(target.names.display(constants[0].0.name), "Proof.helper");
        assert_eq!(target.get(constants[0].0.ty), E::Nat(25));
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].0, 7);
        let Record::Tag(Tag::Protected, protected) = records[0].1 else {
            panic!("protected record")
        };
        assert_eq!(target.names.display(protected), "Proof.helper");
    }

    #[test]
    #[ignore = "requires LEAP_PROOF_SNAPSHOT"]
    fn signature_view_reaches_a_separate_worker_store() {
        use crate::elab::proof_worker::ProofWorker;
        use crate::record::Tag;

        let snapshot = std::env::var("LEAP_PROOF_SNAPSHOT").unwrap();
        let open = |path: &str| {
            let mut m = crate::load(path);
            m.modules = Some(crate::modules::Modules::load(
                std::path::Path::new(path), &mut m.st.names, &m.env,
            ));
            Elab::new(m)
        };
        let mut main = open(&snapshot);
        let module = main.m.modules.as_ref().unwrap().name(0);
        let module_name = main.m.st.names.display(module).to_string();
        main.m.enter_module(module);
        let name = main.m.st.names.of("Proof.worker.helper");
        let ty = main.m.st.mk(E::Nat(71));
        let value = main.m.st.mk(E::Nat(72));
        let constant = Const {
            name, lparams: Vec::new(), ty,
            kind: Kind::Thm { value: value.into(), all: Block::Alone }, unsafe_: false,
        };
        main.m.add_const(constant.clone(), Exported::Axiom);
        main.effects.consts.push(constant);
        let aux_name = main.m.st.names.of("Proof.worker.aux");
        main.m.aux.push(Const {
            name: aux_name, lparams: Vec::new(), ty,
            kind: Kind::Axiom, unsafe_: false,
        }, Exported::AsIs);
        main.module_matchers.push(super::super::matcher::ModuleMatcher {
            name: aux_name, kind: super::super::matcher::ModuleMatcherKind::Matcher(value, false),
        });
        main.module_aux_lemmas.push(super::super::AuxLemma {
            name: aux_name, private: true, defeq: false,
        });
        main.eqn_thm_owner.insert(aux_name, name);
        let committed = Record::Tag(Tag::Protected, name);
        main.m.add_entry(&committed);
        main.module_records.push(committed);
        let visible = Record::Tag(Tag::Noncomputable, name);
        main.m.add_entry(&visible);
        main.effects.entries.push(visible);
        main.effects.entries.layer = 7;
        main.effects.entries.push(Record::Tag(Tag::Defeq, name));
        main.effects.entries.set_layer_visibility(7, false);

        let packet = BranchModuleDelta::at_signature(&main);
        let worker = ProofWorker::start(move || {
            let mut e = open(&snapshot);
            let module = e.m.st.names.of(&module_name);
            e.m.enter_module(module);
            Ok((e, ()))
        }).unwrap();
        let found = worker.submit(move |e| {
            packet.install(e).unwrap();
            let n = e.m.st.names.of("Proof.worker.helper");
            let expected = e.m.st.mk(E::Nat(72));
            assert_eq!(e.m.find(n).and_then(|c| e.m.const_value(c)), Some(expected));
            let aux = e.m.st.names.of("Proof.worker.aux");
            assert!(e.m.find(aux).is_some());
            assert_eq!(e.module_matchers.len(), 1);
            assert_eq!(e.module_matchers[0].name, aux);
            assert_eq!(e.module_matchers[0].kind, super::super::matcher::ModuleMatcherKind::Matcher(expected, false));
            assert_eq!(e.module_aux_lemmas.len(), 1);
            assert_eq!(e.module_aux_lemmas[0].name, aux);
            assert!(e.module_aux_lemmas[0].private);
            assert!(!e.module_aux_lemmas[0].defeq);
            assert_eq!(e.eqn_thm_owner.get(&aux), Some(&n));
            assert!(!e.m.info.defeq.contains(&n));
            (e.m.info.protected.contains(&n), e.module_records.len(), e.effects.entries.len(), e.m.aux.len())
        }).unwrap().recv().unwrap();
        assert_eq!(found, (true, 2, 0, 1));
    }
}
