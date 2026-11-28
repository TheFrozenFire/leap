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
pub(super) struct BranchModuleDelta {
    constants: Vec<u8>,
    module_count: usize,
    exports: Vec<Exported>,
    records: Vec<(RecordLayer, serde_json::Value)>,
    native_lists: BranchNativeLists,
}

/// Module-local entries that Lean extension records do not reconstruct in the native elaborator.
pub(super) struct BranchNativeLists {
    terms: BranchTerms,
    matcher_keys: Vec<Option<bool>>,
    aux_flags: Vec<(bool, bool)>,
}

impl BranchNativeLists {
    fn capture(st: &Store, matchers: &[super::matcher::ModuleMatcher], aux: &[super::AuxLemma]) -> Self {
        let roots = TermRoots {
            names: matchers.iter().map(|entry| entry.name)
                .chain(aux.iter().map(|entry| entry.name)).collect(),
            levels: Vec::new(),
            exprs: matchers.iter().filter_map(|entry| entry.key.map(|(key, _)| key)).collect(),
        };
        Self {
            terms: BranchTerms::capture(st, &roots),
            matcher_keys: matchers.iter().map(|entry| entry.key.map(|(_, compile)| compile)).collect(),
            aux_flags: aux.iter().map(|entry| (entry.private, entry.defeq)).collect(),
        }
    }

    fn install(self, e: &mut Elab<crate::meta::Meta>) {
        assert!(e.module_matchers.is_empty() && e.module_aux_lemmas.is_empty(), "proof worker needs fresh module lists");
        let roots = self.terms.replay(&mut e.m.st);
        let mut names = roots.names.into_iter();
        let mut keys = roots.exprs.into_iter();
        for compile in self.matcher_keys {
            e.module_matchers.push(super::matcher::ModuleMatcher {
                name: names.next().expect("matcher name"),
                key: compile.map(|compile| (keys.next().expect("matcher key"), compile)),
            });
        }
        for (private, defeq) in self.aux_flags {
            e.module_aux_lemmas.push(super::AuxLemma {
                name: names.next().expect("auxiliary lemma name"), private, defeq,
            });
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
                let c = m.env().at(i);
                (m.branch_installation(c.name) == Some(i as u32) && m.sees_name_in_view(c.name))
                    .then(|| (c.clone(), modules.exported_form(current, i).expect("module constant export")))
            })
            .collect::<Vec<_>>();
        let records = e.module_records.iter()
            .map(|record| (crate::record::MODULE_LAYER, record.clone()))
            .chain(e.effects.entries.visible_tagged().map(|(layer, record)| (layer, record.clone())))
            .collect::<Vec<_>>();
        let aux = m.aux.entries().map(|(c, export)| (c.clone(), export)).collect::<Vec<_>>();
        Self::capture_with_aux(&m.st, &constants, &aux, &records,
            &e.module_matchers, &e.module_aux_lemmas)
    }

    /// Install the selected module additions in a worker opened on the same imported snapshot.
    pub(super) fn install(self, e: &mut Elab<crate::meta::Meta>) -> Result<(), String> {
        assert_eq!(e.m.env.len(), e.m.env.imported_len(), "proof worker needs a fresh module view");
        assert!(e.m.aux.is_empty() && e.module_records.is_empty(), "proof worker needs a fresh declaration view");
        let module_count = self.module_count;
        let (constants, records, native_lists) = self.replay(&mut e.m.st)?;
        for (i, (constant, export)) in constants.into_iter().enumerate() {
            if i < module_count {
                e.m.add_const(constant, export);
            } else {
                e.m.aux.push(constant, export);
            }
        }
        // The worker starts at this environment. Its preceding layers cannot be selected by the proof, so their
        // visible records form its module baseline; the proof's own records take fresh layers after this point.
        for (_, record) in records {
            e.m.add_entry(&record);
            e.module_records.push(record);
        }
        native_lists.install(e);
        Ok(())
    }

    pub(super) fn capture(
        st: &Store,
        constants: &[(crate::env::Const, Exported)],
        records: &[(RecordLayer, Record)],
    ) -> Self {
        Self::capture_with_aux(st, constants, &[], records, &[], &[])
    }

    fn capture_with_aux(
        st: &Store,
        constants: &[(crate::env::Const, Exported)],
        aux: &[(crate::env::Const, Exported)],
        records: &[(RecordLayer, Record)],
        matchers: &[super::matcher::ModuleMatcher],
        aux_lemmas: &[super::AuxLemma],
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
            native_lists: BranchNativeLists::capture(st, matchers, aux_lemmas),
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
        Ok((constants, records, self.native_lists))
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Kind};
    use crate::expr::E;
    use crate::record::Tag;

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
                value,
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
        let (constants, records, _) = delta.replay(&mut target).unwrap();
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
            kind: Kind::Thm { value, all: Block::Alone }, unsafe_: false,
        };
        main.m.add_const(constant.clone(), Exported::Axiom);
        main.effects.consts.push(constant);
        let aux_name = main.m.st.names.of("Proof.worker.aux");
        main.m.aux.push(Const {
            name: aux_name, lparams: Vec::new(), ty,
            kind: Kind::Axiom, unsafe_: false,
        }, Exported::AsIs);
        main.module_matchers.push(super::super::matcher::ModuleMatcher {
            name: aux_name, key: Some((value, false)),
        });
        main.module_aux_lemmas.push(super::super::AuxLemma {
            name: aux_name, private: true, defeq: false,
        });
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
            assert_eq!(e.m.find(n).unwrap().value(), Some(expected));
            let aux = e.m.st.names.of("Proof.worker.aux");
            assert!(e.m.find(aux).is_some());
            assert_eq!(e.module_matchers.len(), 1);
            assert_eq!(e.module_matchers[0].name, aux);
            assert_eq!(e.module_matchers[0].key, Some((expected, false)));
            assert_eq!(e.module_aux_lemmas.len(), 1);
            assert_eq!(e.module_aux_lemmas[0].name, aux);
            assert!(e.module_aux_lemmas[0].private);
            assert!(!e.module_aux_lemmas[0].defeq);
            assert!(!e.m.info.defeq.contains(&n));
            (e.m.info.protected.contains(&n), e.module_records.len(), e.effects.entries.len(), e.m.aux.len())
        }).unwrap().recv().unwrap();
        assert_eq!(found, (true, 2, 0, 1));
    }
}
