use super::*;
use crate::declaration::{
    Constructor, Declaration, Inductive, InductiveBlock, MutualDefinition, Safety, Signature,
};
use crate::env::{Hints, Kind};
use crate::term::{Expr, Node};
use std::num::NonZeroUsize;

const TOOLCHAIN: Digest = [17; 32];

fn input() -> Input {
    Input::new(NonZeroUsize::MIN)
}

fn module<'a>(
    index: u32,
    name: &'a str,
    imports: &'a [Import<'a>],
    direct_imports: &'a [u32],
) -> Module<'a> {
    Module {
        index,
        name,
        imports,
        direct_imports,
        toolchain: TOOLCHAIN,
    }
}

fn begin(input: &mut Input, module: &Module<'_>) -> ModuleCheckpoint {
    input.name_native_module(module.index, module.name).unwrap();
    input.begin_module_artifact(module).unwrap()
}

fn import(input: &mut Input, module: &Module<'_>, section: &Section) {
    input.name_native_module(module.index, module.name).unwrap();
    assert_eq!(
        input
            .import_module_artifact(module, &section.bytes, section.hash)
            .unwrap(),
        Provenance::Source
    );
}

fn axiom(input: &mut Input, display: &str, ty: Expr) -> Name {
    let display = input.env.name(display);
    let name = input.declaration_name(display);
    input
        .declare(Declaration::Axiom {
            signature: Signature {
                name,
                params: Vec::new(),
                ty,
            },
            unsafe_: false,
        })
        .unwrap();
    name
}

fn foundation(input: &mut Input, module: &Module<'_>) -> Section {
    let checkpoint = begin(input, module);
    let prop = input.t.node(Node::Sort(0));
    let claim = axiom(input, "Claim", prop);
    let claim = input.t.constant(claim, &[]);
    axiom(input, "Claim.proof", claim);
    axiom(input, "Witness.rec_1", prop);
    let numeric = input.env.name("Numeric");
    let numeric = input.env.num_name(numeric, (1u64 << 40).into());
    input
        .declare(Declaration::Axiom {
            signature: Signature {
                name: numeric,
                params: vec![],
                ty: prop,
            },
            unsafe_: false,
        })
        .unwrap();
    let one = input.t.succ(0);
    let sort = input.t.node(Node::Sort(one));
    let display = input.env.name("Witness");
    let name = input.declaration_name(display);
    let constructor = input.env.str_name(display, "intro");
    let constructor = input.declaration_name(constructor);
    let value_type = input.t.constant(name, &[]);
    input
        .declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name,
                    params: Vec::new(),
                    ty: sort,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: constructor,
                        params: Vec::new(),
                        ty: value_type,
                    },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        }))
        .unwrap();
    input
        .commit_module_artifact(checkpoint, module, Provenance::Source)
        .unwrap()
}

fn dependent(input: &mut Input, module: &Module<'_>) -> Section {
    let checkpoint = begin(input, module);
    let prop = input.t.node(Node::Sort(0));
    let claim = input.env.name("Claim");
    let claim = input.visible_constant(claim);
    let value = input.t.constant(claim, &[]);
    let alias = input.env.name("Alias");
    let name = input.declaration_name(alias);
    input
        .declare(Declaration::Definition {
            signature: Signature {
                name,
                params: Vec::new(),
                ty: prop,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let proof = input.env.name("Claim.proof");
    let proof = input.visible_constant(proof);
    let proof = input.t.constant(proof, &[]);
    let name = input.env.name("AliasProof");
    input
        .declare(Declaration::Theorem {
            signature: Signature {
                name,
                params: vec![],
                ty: value,
            },
            value: proof,
        })
        .unwrap();
    input
        .commit_module_artifact(checkpoint, module, Provenance::Source)
        .unwrap()
}

#[test]
fn committed_sections_replay_over_relocated_imports() {
    let mut producer = input();
    let orig_foundation = module(1, "Foundation", &[], &[]);
    let first = foundation(&mut producer, &orig_foundation);
    let deps = [Import {
        module: 1,
        name: "Foundation",
        hash: first.hash,
    }];
    let original = module(2, "Consumer", &deps, &[1, 1]);
    let second = dependent(&mut producer, &original);

    let mut consumer = input();
    let unrelated = consumer.checkpoint().unwrap();
    consumer.enter_module(90, "Unrelated", &[]).unwrap();
    let prop = consumer.t.node(Node::Sort(0));
    let other_claim = axiom(&mut consumer, "Claim", prop);
    let other_claim_type = consumer.t.constant(other_claim, &[]);
    axiom(&mut consumer, "Claim.proof", other_claim_type);
    consumer.commit_checkpoint(&unrelated).unwrap();

    import(&mut consumer, &module(18, "Foundation", &[], &[]), &first);
    let deps = [Import {
        module: 18,
        name: "Foundation",
        hash: first.hash,
    }];
    import(
        &mut consumer,
        &module(19, "Consumer", &deps, &[18, 18]),
        &second,
    );

    let alias = consumer.env.name("Alias");
    let declaration = consumer.env.get(alias).unwrap();
    let Kind::Definition {
        value,
        hints: Hints::Abbrev,
    } = declaration.kind
    else {
        panic!("lost definition")
    };
    let Node::Const(claim, _) = &consumer.t.nodes[value as usize] else {
        panic!("lost constant reference")
    };
    assert_ne!(*claim, other_claim);
    assert_eq!(consumer.committed_display_name(*claim), other_claim);
    let recursor = consumer.env.name("Witness.rec");
    assert!(
        matches!(&consumer.env.get(recursor).unwrap().kind, Kind::Recursor { rules, .. } if rules.len() == 1)
    );
    let numeric = consumer.env.name("Numeric");
    let numeric = consumer.env.num_name(numeric, (1u64 << 40).into());
    assert!(consumer.env.get(numeric).is_ok());
    assert_eq!(consumer.count, producer.count + 2);

    let count = consumer.count;
    let checkpoint = consumer.checkpoint().unwrap();
    consumer.enter_module(20, "Redeclaration", &[19]).unwrap();
    let theorem = consumer.env.name("AliasProof");
    let proof = consumer.env.name("Claim.proof");
    let proof = consumer.visible_constant(proof);
    let proof = consumer.t.constant(proof, &[]);
    consumer
        .declare(Declaration::Theorem {
            signature: Signature {
                name: theorem,
                params: vec![],
                ty: value,
            },
            value: proof,
        })
        .unwrap();
    consumer.commit_checkpoint(&checkpoint).unwrap();
    assert_eq!(consumer.count, count);

    let mut rebuilt = input();
    let unrelated = rebuilt.checkpoint().unwrap();
    rebuilt.enter_module(90, "Unrelated", &[]).unwrap();
    let prop = rebuilt.t.node(Node::Sort(0));
    let other_claim = axiom(&mut rebuilt, "Claim", prop);
    let other_claim_type = rebuilt.t.constant(other_claim, &[]);
    axiom(&mut rebuilt, "Claim.proof", other_claim_type);
    rebuilt.commit_checkpoint(&unrelated).unwrap();
    import(&mut rebuilt, &module(18, "Foundation", &[], &[]), &first);
    let actual = dependent(&mut rebuilt, &module(19, "Consumer", &deps, &[18, 18]));
    assert_eq!(actual.bytes, second.bytes);
}

#[test]
fn generated_names_relocate_independently_of_submitted_names() {
    let mut original = input();
    let module = module(1, "Foundation", &[], &[]);
    let section = foundation(&mut original, &module);

    let with_unrelated = || {
        let mut input = input();
        let checkpoint = input.checkpoint().unwrap();
        input.enter_module(90, "Unrelated", &[]).unwrap();
        let prop = input.t.node(Node::Sort(0));
        axiom(&mut input, "Witness", prop);
        input.commit_checkpoint(&checkpoint).unwrap();
        input
    };
    let rebuilt = foundation(&mut with_unrelated(), &module);
    assert_eq!(rebuilt.bytes, section.bytes);

    let mut replayed = with_unrelated();
    import(&mut replayed, &module, &section);
    let checkpoint = replayed.checkpoint().unwrap();
    replayed.enter_module(2, "Consumer", &[1]).unwrap();
    let display = replayed.env.name("Witness");
    let former = replayed.visible_constant(display);
    let constructor = replayed.env.name("Witness.intro");
    let recursor = replayed.env.name("Witness.rec");
    let recursor = replayed.visible_constant(recursor);
    assert_ne!(former, display);
    assert_eq!(recursor, replayed.env.str_name(former, "rec"));
    assert!(
        matches!(replayed.env.get(constructor).unwrap().kind, Kind::Constructor { induct, .. } if induct == former)
    );
    replayed.rollback(checkpoint).unwrap();
}

#[test]
fn rejects_truncation_wrong_manifest_and_trailing_data_atomically() {
    let mut producer = input();
    let module = module(1, "Foundation", &[], &[]);
    let section = foundation(&mut producer, &module);

    let mut reader = input();
    reader
        .name_native_module(module.index, module.name)
        .unwrap();
    let saved = (reader.env.names.len(), reader.t.checkpoint(), reader.count);
    for len in 0..section.bytes.len() {
        let truncated = &section.bytes[..len];
        assert!(
            reader
                .import_module_artifact(&module, truncated, section_hash(truncated))
                .is_err(),
            "length {len}"
        );
        assert_eq!(
            (reader.env.names.len(), reader.t.checkpoint(), reader.count),
            saved
        );
        assert_eq!(reader.env.decls.len(), 0);
    }
    let mut appended = section.bytes.clone();
    appended.push(0);
    assert!(
        reader
            .import_module_artifact(&module, &appended, section_hash(&appended))
            .is_err()
    );
    let mut wrong = module;
    wrong.toolchain[0] ^= 1;
    assert!(
        reader
            .import_module_artifact(&wrong, &section.bytes, section.hash)
            .is_err()
    );
    wrong.toolchain = TOOLCHAIN;
    reader
        .import_module_artifact(&wrong, &section.bytes, section.hash)
        .unwrap();
    assert_eq!(reader.env.decls.len(), producer.env.decls.len());
}

#[test]
fn rejects_a_manifest_that_changes_the_import_identity() {
    let mut producer = input();
    let base = module(1, "Foundation", &[], &[]);
    let first = foundation(&mut producer, &base);
    let imports = [Import {
        module: 1,
        name: "Foundation",
        hash: first.hash,
    }];
    let source = module(2, "Consumer", &imports, &[1, 1]);
    let section = dependent(&mut producer, &source);

    let mut reader = input();
    import(&mut reader, &base, &first);
    reader
        .name_native_module(source.index, source.name)
        .unwrap();
    let wrong = module(2, "Consumer", &imports, &[1]);
    assert!(
        reader
            .import_module_artifact(&wrong, &section.bytes, section.hash)
            .is_err()
    );
    let broken = [Import {
        hash: [12; 32],
        ..imports[0]
    }];
    let wrong = module(2, "Consumer", &broken, &[1, 1]);
    assert!(
        reader
            .import_module_artifact(&wrong, &section.bytes, section.hash)
            .is_err()
    );
    reader
        .import_module_artifact(&source, &section.bytes, section.hash)
        .unwrap();
}

#[test]
fn shared_universe_dag_does_not_require_recursive_validation() {
    let module = module(1, "UniverseDag", &[], &[]);
    let mut writer = Writer::default();
    manifest::write(
        &mut writer,
        module.name,
        &module.toolchain,
        Provenance::Source,
        &[],
        &[],
    )
    .unwrap();
    writer.count(0).unwrap(); // names
    let levels = 4096;
    writer.count(levels).unwrap();
    writer.byte(0);
    for i in 1..levels {
        writer.byte(3);
        let child = Row::local(i - 1).unwrap();
        writer.row(child);
        writer.row(child);
    }
    writer.count(0).unwrap(); // declaration blocks
    writer.count(1).unwrap(); // terms
    writer.byte(1);
    writer.row(Row::local(levels - 1).unwrap());

    let mut input = input();
    input.name_native_module(module.index, module.name).unwrap();
    input
        .import_module_artifact(&module, &writer.bytes, section_hash(&writer.bytes))
        .unwrap();
    let rows = &input.views.artifacts[&module.index].rows;
    assert_eq!(rows.levels.len(), levels);
    assert_eq!(rows.terms.len(), 1);
    assert!(!input.t.meta[rows.terms[0] as usize].polymorphic);
}

#[test]
fn replay_keeps_same_block_references_and_provenance() {
    let module = module(9, "Recursive", &[], &[]);
    let mut producer = input();
    let checkpoint = begin(&mut producer, &module);
    let ty = producer.t.node(Node::Sort(0));
    let left = producer.env.name("left");
    let right = producer.env.name("right");
    let defs = [(left, right), (right, left)]
        .into_iter()
        .map(|(name, other)| MutualDefinition {
            signature: Signature {
                name,
                params: Vec::new(),
                ty,
            },
            value: producer.t.constant(other, &[]),
            hints: Hints::Opaque,
        })
        .collect();
    producer
        .declare(Declaration::MutualDefinitions {
            defs,
            safety: Safety::Unsafe,
        })
        .unwrap();
    let section = producer
        .commit_module_artifact(checkpoint, &module, Provenance::StandIn)
        .unwrap();

    let mut reader = input();
    reader
        .name_native_module(module.index, module.name)
        .unwrap();
    assert_eq!(
        reader
            .import_module_artifact(&module, &section.bytes, section.hash)
            .unwrap(),
        Provenance::StandIn
    );
    assert_eq!(reader.count, producer.count);
    let left = reader.env.name("left");
    let right = reader.env.name("right");
    for (name, expected) in [(left, right), (right, left)] {
        let declaration = reader.env.get(name).unwrap();
        assert!(declaration.unsafe_);
        let Kind::Definition { value, .. } = declaration.kind else {
            panic!("lost definition")
        };
        assert!(
            matches!(reader.t.nodes[value as usize], Node::Const(other, _) if other == expected)
        );
    }
}

#[test]
fn native_entry_rejects_an_unowned_base_declaration() {
    let mut input = input();
    let ty = input.t.node(Node::Sort(0));
    axiom(&mut input, "Unowned", ty);
    input.flush().unwrap();
    let module = module(1, "Native", &[], &[]);
    input.name_native_module(module.index, module.name).unwrap();
    let Err(error) = input.begin_module_artifact(&module) else {
        panic!("accepted unowned base")
    };
    assert!(error.to_string().contains("unowned declarations"));
    assert_eq!(input.count, 1);
}

#[test]
fn an_encoding_failure_discards_the_committed_module() {
    let module = module(1, "Publisher", &[], &[]);
    let mut input = input();
    let checkpoint = begin(&mut input, &module);
    let prop = input.t.node(Node::Sort(0));
    let required = axiom(&mut input, "Required", prop);
    let proposition = input.t.constant(required, &[]);
    axiom(&mut input, "Requires", proposition);
    // Retain the accepted declarations while making one of them unaddressable to the encoder.
    input.views.installed_blocks.remove(0);
    let Err(error) = input.commit_module_artifact(checkpoint, &module, Provenance::Source) else {
        panic!("encoded an incomplete declaration block list")
    };
    assert!(error.to_string().contains("outside artifact imports"));
    assert_eq!(input.count, 0);
    assert_eq!(input.env.decls.len(), 0);
    let retry = input.begin_module_artifact(&module).unwrap();
    input.rollback_module_artifact(retry).unwrap();
}

#[test]
fn enclosing_rollback_discards_artifact_rows() {
    let module = module(1, "Foundation", &[], &[]);
    let mut producer = input();
    producer
        .name_native_module(module.index, module.name)
        .unwrap();
    let outer = producer.checkpoint().unwrap();
    let checkpoint = producer.begin_module_artifact(&module).unwrap();
    let prop = producer.t.node(Node::Sort(0));
    axiom(&mut producer, "Claim", prop);
    let section = producer
        .commit_module_artifact(checkpoint, &module, Provenance::Source)
        .unwrap();
    assert!(producer.views.artifacts.contains_key(&module.index));
    producer.rollback(outer).unwrap();
    assert!(producer.env.decls.len() == 0);
    assert!(!producer.views.artifacts.contains_key(&module.index));

    let outer = producer.checkpoint().unwrap();
    producer
        .import_module_artifact(&module, &section.bytes, section.hash)
        .unwrap();
    assert!(producer.views.artifacts.contains_key(&module.index));
    producer.rollback(outer).unwrap();
    assert!(producer.env.decls.len() == 0);
    assert!(!producer.views.artifacts.contains_key(&module.index));

    producer
        .import_module_artifact(&module, &section.bytes, section.hash)
        .unwrap();
    assert_eq!(producer.env.decls.len(), 1);
}
