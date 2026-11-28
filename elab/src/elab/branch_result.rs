//! An elaborated declaration transported back to the command thread.
use super::decl::{DeclKind, Elaborated, PreDefGroup, PreDefRealization};
use crate::branch_terms::{BranchSyntax, BranchTerms, TermRoots};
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
    exports: Vec<Exported>,
    records: Vec<(RecordLayer, serde_json::Value)>,
}

impl BranchModuleDelta {
    pub(super) fn capture(
        st: &Store,
        constants: &[(crate::env::Const, Exported)],
        records: &[(RecordLayer, Record)],
    ) -> Self {
        let wire = crate::build::write::Writer::transport(
            st,
            &constants.iter().map(|(c, _)| c).collect::<Vec<_>>(),
        );
        Self {
            constants: wire,
            exports: constants.iter().map(|(_, export)| *export).collect(),
            records: records
                .iter()
                .map(|(layer, record)| (*layer, record.to_json(&st.names)))
                .collect(),
        }
    }

    pub(super) fn replay(
        self,
        st: &mut Store,
    ) -> Result<
        (
            Vec<(crate::env::Const, Exported)>,
            Vec<(RecordLayer, Record)>,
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
        Ok((constants, records))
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
        let (constants, records) = delta.replay(&mut target).unwrap();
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
}
