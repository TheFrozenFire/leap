use super::*;
use crate::declaration::{
    Constructor, Declaration, Inductive, InductiveBlock, MutualDefinition, Safety, Signature,
};
use crate::env::{Hints, Kind};
use crate::parse::{Index, IndexMap};
use crate::term::{Expr, Node};
use std::num::NonZeroUsize;

const TOOLCHAIN: Digest = [17; 32];

const BOOTSTRAP_FOUNDATION: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"proof"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}
"#;

const BOOTSTRAP_DEPENDENT: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"proof"}}
{"in":3,"str":{"pre":1,"str":"theorem"}}
{"ie":0,"const":{"name":1,"us":[]}}
{"ie":1,"const":{"name":2,"us":[]}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":1}}
"#;

fn input() -> Input {
    Input::new(NonZeroUsize::MIN)
}

fn module<'a>(
    index: u32,
    name: &'a str,
    imports: &'a [Import],
) -> Module<'a> {
    Module {
        index,
        name,
        imports,
        toolchain: TOOLCHAIN,
        partial_axioms: &[],
    }
}

fn begin(input: &mut Input, module: &Module<'_>) -> ModuleCheckpoint {
    input.name_native_module(module.index, module.name).unwrap();
    input.begin_module_artifact(module).unwrap()
}

fn commit_stock_fixture(input: &mut Input, module: &Module<'_>, fragment: &[u8]) -> Result<Section> {
    let names = std::mem::replace(&mut input.names, IndexMap::from_iter([(Index::Small(0), 0)]));
    let levels = std::mem::replace(&mut input.levels, IndexMap::from_iter([(Index::Small(0), 0)]));
    let exprs = std::mem::take(&mut input.exprs);
    let result = (|| {
        let checkpoint = input.begin_module_artifact(module)?;
        if let Err(error) = input.read_trusted_fragment(fragment) {
            input.rollback_module_artifact(checkpoint)?;
            return Err(error);
        }
        input.commit_module_artifact(checkpoint, module, Provenance::StockBootstrap)
    })();
    input.names = names;
    input.levels = levels;
    input.exprs = exprs;
    result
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

#[test]
fn bootstrap_fragments_use_local_indices_and_exact_imports() {
    let mut producer = input();
    let foundation = module(1, "Foundation", &[]);
    let orphan = module(2, "Dependent", &[]);
    producer.name_native_module(1, foundation.name).unwrap();
    producer.name_native_module(2, orphan.name).unwrap();
    let a = commit_stock_fixture(&mut producer, &foundation, BOOTSTRAP_FOUNDATION.as_bytes())
        .unwrap();
    let error = commit_stock_fixture(&mut producer, &orphan, BOOTSTRAP_DEPENDENT.as_bytes())
        .err()
        .expect("bootstrap declaration references an unimported module");
    // The trusted rows' dependency walk refuses the unimported constant as any declaration's does.
    assert!(error.to_string().contains("unknown constant Claim"), "{error}");
    assert_eq!(producer.env.decls().len(), 2);

    let imports = [Import { module: 1, hash: a.hash }];
    let dependent = module(2, "Dependent", &imports);
    let b = commit_stock_fixture(&mut producer, &dependent, BOOTSTRAP_DEPENDENT.as_bytes())
        .unwrap();
    let mut lane = input();
    for (module, section) in [(&foundation, &a), (&dependent, &b)] {
        lane.name_native_module(module.index, module.name).unwrap();
        assert_eq!(
            lane.import_module_artifact(module, &section.bytes, section.hash).unwrap(),
            Provenance::StockBootstrap,
        );
    }
    let fingerprint = |input: &Input| {
        let name = input.env.name_map()["Claim.theorem"];
        match input.env.get(name).unwrap().identity.as_deref() {
            Some(crate::env::Identity::Theorem { fingerprint }) => *fingerprint,
            _ => panic!("bootstrap theorem must have a fingerprint"),
        }
    };
    assert_eq!(fingerprint(&lane), fingerprint(&producer));
}

#[test]
fn bootstrap_scopes_independent_realizations() {
    let realization = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"realization"}}
{"const":{"name":1,"us":[]},"ie":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}
"#;
    let use_realization = br#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"Claim"}}
{"in":2,"str":{"pre":1,"str":"realization"}}
{"in":3,"str":{"pre":1,"str":"useRealization"}}
{"const":{"name":1,"us":[]},"ie":0}
{"const":{"name":2,"us":[]},"ie":1}
{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}
"#;
    let mut producer = input();
    let mut bootstrap = |module: &Module<'_>, fragment| {
        producer.name_native_module(module.index, module.name).unwrap();
        commit_stock_fixture(&mut producer, module, fragment).unwrap()
    };
    let foundation = module(1, "Foundation", &[]);
    let base = bootstrap(&foundation, BOOTSTRAP_FOUNDATION.as_bytes());
    let base_import = Import { module: 1, hash: base.hash };
    let left = module(2, "Left", std::slice::from_ref(&base_import));
    let right = module(3, "Right", std::slice::from_ref(&base_import));
    let a = bootstrap(&left, realization);
    let b = bootstrap(&right, realization);
    let imports = [
        Import { module: 2, hash: a.hash },
        Import { module: 3, hash: b.hash },
    ];
    let joined = module(4, "Joined", &imports);
    let c = bootstrap(&joined, use_realization);
    let direct = [Import { module: 4, hash: c.hash }];
    let downstream = module(5, "Downstream", &direct);
    let downstream_fragment = std::str::from_utf8(use_realization)
        .unwrap()
        .replace("useRealization", "useTransitiveRealization");
    let d = bootstrap(&downstream, downstream_fragment.as_bytes());
    let resolved = downstream.resolve_imports(&producer).unwrap();
    let mut wire = Reader::new(&d.bytes);
    manifest::read(&mut wire, &downstream, &resolved.modules).unwrap();
    let slots = manifest::read_references(&mut wire, &producer, &downstream).unwrap();
    let mut names: Vec<_> = slots.iter().map(|slot| slot.name.as_ref()).collect();
    names.sort_unstable();
    assert_eq!(names, ["Foundation", "Right"]);

    let mut lane = input();
    for (module, section) in [(&foundation, &base), (&left, &a), (&right, &b), (&joined, &c), (&downstream, &d)] {
        lane.name_native_module(module.index, module.name).unwrap();
        lane.import_module_artifact(module, &section.bytes, section.hash).unwrap();
    }
    for input in [&producer, &lane] {
        let name = input.env.name_map()["Claim.realization"];
        let copy = input.env.name_map()["Claim.realization._leap_copy.#1"];
        assert_eq!(input.declaration_identity(name).unwrap().module, crate::parse::ModuleIdentity::Native("Left"));
        assert_eq!(input.declaration_identity(copy).unwrap().module, crate::parse::ModuleIdentity::Native("Right"));
        for consumer in ["Claim.useRealization", "Claim.useTransitiveRealization"] {
            let use_name = input.env.name_map()[consumer];
            let Kind::Definition { value, .. } = input.env.get(use_name).unwrap().kind else {
                panic!("expected realization consumer");
            };
            assert!(matches!(input.t.nodes[value as usize], Node::Const(n, _) if n == copy), "{consumer}");
        }
    }
}

#[test]
fn bootstrap_resolves_terms_and_members_of_copied_packages() {
    // This package includes a forward reference from one definition to a sibling.
    let stock = include_bytes!("../../tests/mutual-definitions/unsafe-clique.ndjson");
    let mut producer = input();
    let mut lane = input();
    for (index, label) in [(1, "First"), (2, "Second")] {
        let module = module(index, label, &[]);
        for input in [&mut producer, &mut lane] {
            input.name_native_module(index, label).unwrap();
        }
        let section = commit_stock_fixture(&mut producer, &module, &stock[..]).unwrap();
        lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap();
    }
    for input in [&producer, &lane] {
        let first = input.env.name_map()["loop._unsafe_rec"];
        let copied = input.env.name_map()["loop._unsafe_rec._leap_copy.#1"];
        assert_eq!(input.declaration_identity(first).unwrap().module, crate::parse::ModuleIdentity::Native("First"));
        assert_eq!(input.declaration_identity(copied).unwrap().module, crate::parse::ModuleIdentity::Native("Second"));
    }
}

#[test]
fn bootstrap_recursors_follow_their_copied_former() {
    let stock = include_str!("../../tests/api/quotient.ndjson");
    let end = stock.find("{\"inductive\":").unwrap();
    let end = end + stock[end..].find('\n').unwrap();
    let fragment = stock[..end].replace(r#""str":"Eq""#, r#""str":"SampleEq""#);
    let mut producer = input();
    let mut lane = input();
    for (index, label) in [(1, "First"), (2, "Second")] {
        let module = module(index, label, &[]);
        for input in [&mut producer, &mut lane] {
            input.name_native_module(index, label).unwrap();
        }
        let section = commit_stock_fixture(&mut producer, &module, fragment.as_bytes()).unwrap();
        lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap();
    }
    for input in [&producer, &lane] {
        let former = input.env.name_map()["SampleEq._leap_copy.#1"];
        let recursor = input.env.name_map()["SampleEq._leap_copy.#1.rec"];
        assert!(matches!(input.env.get(recursor).unwrap().kind, Kind::Recursor { induct, .. } if induct == former));
    }
}

#[test]
fn bootstrap_unsafe_inductives_replay_as_unsafe_axioms() {
    let mut producer = input();
    let module = module(1, "Unsafe", &[]);
    producer.name_native_module(1, module.name).unwrap();
    let stock = include_bytes!("../../tests/api/unsafe.ndjson");
    let section = commit_stock_fixture(&mut producer, &module, &stock[..]).unwrap();
    let mut lane = input();
    lane.name_native_module(1, module.name).unwrap();
    assert_eq!(
        lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap(),
        Provenance::StockBootstrap,
    );
    assert_eq!(lane.count, producer.count);
    for name in ["UnsafeBox", "UnsafeBox.mk", "UnsafeBox.rec"] {
        let d = lane.env.get(lane.env.name_map()[name]).unwrap();
        assert!(d.unsafe_ && matches!(d.kind, Kind::Axiom));
    }
}

#[test]
fn bootstrap_preserves_kernel_packages_and_unsafe_mutual_blocks() {
    let fixtures: [&[u8]; 2] = [
        include_bytes!("../../tests/api/quotient.ndjson"),
        include_bytes!("../../tests/mutual-definitions/unsafe-clique.ndjson"),
    ];
    for stock in fixtures {
        let mut producer = input();
        let module = module(1, "Stock", &[]);
        producer.name_native_module(1, module.name).unwrap();
        let section = commit_stock_fixture(&mut producer, &module, stock).unwrap();
        let mut lane = input();
        lane.name_native_module(1, module.name).unwrap();
        assert_eq!(
            lane.import_module_artifact(&module, &section.bytes, section.hash).unwrap(),
            Provenance::StockBootstrap,
        );
        assert_eq!(lane.env.decls().len(), producer.env.decls().len());
        assert_eq!(lane.count, producer.count);
    }
}

#[test]
fn import_rejects_relocating_a_reserved_declaration() {
    let left = module(1, "Left", &[]);
    let right = module(2, "Right", &[]);
    let stock = include_bytes!("../../tests/api/quotient.ndjson");
    let build = |module: &Module<'_>| {
        let mut producer = input();
        producer.name_native_module(module.index, module.name).unwrap();
        commit_stock_fixture(&mut producer, module, &stock[..]).unwrap()
    };
    let a = build(&left);
    let b = build(&right);
    let mut lane = input();
    lane.name_native_module(left.index, left.name).unwrap();
    lane.name_native_module(right.index, right.name).unwrap();
    lane.import_module_artifact(&left, &a.bytes, a.hash).unwrap();
    let before = (lane.env.decls().len(), lane.name_count(), lane.term_counts());
    let error = lane.import_module_artifact(&right, &b.bytes, b.hash).unwrap_err();
    assert!(error.to_string().contains("cannot relocate a reserved or builtin"));
    assert_eq!(before, (lane.env.decls().len(), lane.name_count(), lane.term_counts()));
}

#[test]
fn publication_rejects_a_reserved_declaration_under_an_alias() {
    let mut producer = input();
    let stock = module(1, "Stock", &[]);
    producer.name_native_module(stock.index, stock.name).unwrap();
    let fragment = include_bytes!("../../tests/api/quotient.ndjson");
    commit_stock_fixture(&mut producer, &stock, &fragment[..]).unwrap();

    let before = (producer.env.decls().len(), producer.name_count(), producer.term_counts());
    let unrelated = module(2, "Unrelated", &[]);
    let checkpoint = begin(&mut producer, &unrelated);
    let prop = producer.t.node(Node::Sort(0));
    let alias = axiom(&mut producer, "Eq", prop);
    assert_ne!(alias, producer.env.name_map()["Eq"]);
    let error = producer
        .commit_module_artifact(checkpoint, &unrelated, Provenance::Source)
        .err()
        .expect("publication rejects an alias for the reserved display name");
    assert!(error.to_string().contains("cannot relocate a reserved or builtin"));
    assert_eq!(before, (producer.env.decls().len(), producer.name_count(), producer.term_counts()));
}

/// A module without imports is committed with the toolchain it was entered with, or not at all.
#[test]
fn publication_rejects_a_toolchain_other_than_the_entered_one() {
    let mut producer = input();
    let alone = module(1, "Alone", &[]);
    let before = (producer.env.decls().len(), producer.name_count(), producer.term_counts());
    let checkpoint = begin(&mut producer, &alone);
    let prop = producer.t.node(Node::Sort(0));
    axiom(&mut producer, "a", prop);
    let mut other = module(1, "Alone", &[]);
    other.toolchain[0] ^= 1;
    let error = producer
        .commit_module_artifact(checkpoint, &other, Provenance::Source)
        .err()
        .expect("publication rejects another toolchain");
    assert!(error.to_string().contains("toolchain differs from the entered module"));
    assert_eq!(before, (producer.env.decls().len(), producer.name_count(), producer.term_counts()));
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
    let orig_foundation = module(1, "Foundation", &[]);
    let first = foundation(&mut producer, &orig_foundation);
    let deps = [Import {
        module: 1,
        hash: first.hash,
    }; 2];
    let original = module(2, "Consumer", &deps);
    let second = dependent(&mut producer, &original);

    let mut consumer = input();
    let unrelated = consumer.checkpoint().unwrap();
    consumer.enter_module(90, "Unrelated", &[]).unwrap();
    let prop = consumer.t.node(Node::Sort(0));
    let other_claim = axiom(&mut consumer, "Claim", prop);
    let other_claim_type = consumer.t.constant(other_claim, &[]);
    axiom(&mut consumer, "Claim.proof", other_claim_type);
    consumer.commit_checkpoint(&unrelated).unwrap();

    import(&mut consumer, &module(18, "Foundation", &[]), &first);
    let deps = [Import {
        module: 18,
        hash: first.hash,
    }; 2];
    import(
        &mut consumer,
        &module(19, "Consumer", &deps),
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
    import(&mut rebuilt, &module(18, "Foundation", &[]), &first);
    let actual = dependent(&mut rebuilt, &module(19, "Consumer", &deps));
    assert_eq!(actual.bytes, second.bytes);
}

#[test]
fn generated_names_relocate_independently_of_submitted_names() {
    let mut original = input();
    let module = module(1, "Foundation", &[]);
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
    let module = module(1, "Foundation", &[]);
    let section = foundation(&mut producer, &module);

    let mut reader = input();
    reader
        .name_native_module(module.index, module.name)
        .unwrap();
    let saved = (reader.env.names().len(), reader.t.checkpoint(), reader.count);
    for len in 0..section.bytes.len() {
        let truncated = &section.bytes[..len];
        assert!(
            reader
                .import_module_artifact(&module, truncated, section_hash(truncated))
                .is_err(),
            "length {len}"
        );
        assert_eq!(
            (reader.env.names().len(), reader.t.checkpoint(), reader.count),
            saved
        );
        assert_eq!(reader.env.decls().len(), 0);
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
    assert_eq!(reader.env.decls().len(), producer.env.decls().len());
}

#[test]
fn rejects_a_manifest_that_changes_the_import_identity() {
    let mut producer = input();
    let base = module(1, "Foundation", &[]);
    let first = foundation(&mut producer, &base);
    let imports = [Import {
        module: 1,
        hash: first.hash,
    }; 2];
    let source = module(2, "Consumer", &imports);
    let section = dependent(&mut producer, &source);

    let mut reader = input();
    import(&mut reader, &base, &first);
    reader
        .name_native_module(source.index, source.name)
        .unwrap();
    let wrong = module(2, "Consumer", &imports[..1]);
    assert!(
        reader
            .import_module_artifact(&wrong, &section.bytes, section.hash)
            .is_err()
    );
    let broken = [Import {
        hash: [12; 32],
        ..imports[0]
    }; 2];
    let wrong = module(2, "Consumer", &broken);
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
fn rejects_a_sparse_reference_to_an_unrelated_artifact() {
    let mut producer = input();
    let base = module(1, "Foundation", &[]);
    let first = foundation(&mut producer, &base);
    let unrelated = module(2, "Unrelated", &[]);
    let checkpoint = begin(&mut producer, &unrelated);
    let other = producer
        .commit_module_artifact(checkpoint, &unrelated, Provenance::Source)
        .unwrap();
    let imports = [Import { module: base.index, hash: first.hash }];
    let consumer = module(3, "Consumer", &imports);
    let section = dependent(&mut producer, &consumer);

    let mut reader = Reader::new(&section.bytes);
    let resolved = consumer.resolve_imports(&producer).unwrap();
    manifest::read(&mut reader, &consumer, &resolved.modules).unwrap();
    assert_eq!(reader.count(36).unwrap(), 1);
    let start = section.bytes.len() - reader.remaining_len();
    assert_eq!(reader.text().unwrap(), base.name);
    reader.bytes(32).unwrap();
    let end = section.bytes.len() - reader.remaining_len();

    let mut altered = Writer { bytes: section.bytes[..start].to_vec() };
    altered.blob(unrelated.name.as_bytes()).unwrap();
    altered.bytes.extend_from_slice(&other.hash);
    altered.bytes.extend_from_slice(&section.bytes[end..]);
    let mut lane = input();
    import(&mut lane, &base, &first);
    import(&mut lane, &unrelated, &other);
    lane.name_native_module(consumer.index, consumer.name).unwrap();
    let error = lane
        .import_module_artifact(&consumer, &altered.bytes, section_hash(&altered.bytes))
        .unwrap_err();
    assert!(error.to_string().contains("reference module is outside its imports"));
    assert!(!lane.in_module());
    lane.import_module_artifact(&consumer, &section.bytes, section.hash).unwrap();
}

#[test]
fn shared_universe_dag_does_not_require_recursive_validation() {
    let module = module(1, "UniverseDag", &[]);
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
    let InstalledRows::Owned { rows, .. } = &input.views.artifacts[&module.index].rows else {
        panic!("replay should own its tables");
    };
    assert_eq!(rows.levels.len(), levels);
    assert_eq!(rows.terms.len(), 1);
    assert!(!input.t.meta[rows.terms[0] as usize].polymorphic);
}

#[test]
fn replay_keeps_same_block_references_and_provenance() {
    let module = module(9, "Recursive", &[]);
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
    let module = module(1, "Native", &[]);
    input.name_native_module(module.index, module.name).unwrap();
    let Err(error) = input.begin_module_artifact(&module) else {
        panic!("accepted unowned base")
    };
    assert!(error.to_string().contains("unowned declarations"));
    assert_eq!(input.count, 1);
}

#[test]
fn an_encoding_failure_discards_the_committed_module() {
    let module = module(1, "Publisher", &[]);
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
    assert_eq!(input.env.decls().len(), 0);
    let retry = input.begin_module_artifact(&module).unwrap();
    input.rollback_module_artifact(retry).unwrap();
}

#[test]
fn enclosing_rollback_discards_artifact_rows() {
    let module = module(1, "Foundation", &[]);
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
    assert!(producer.env.decls().len() == 0);
    assert!(!producer.views.artifacts.contains_key(&module.index));

    let outer = producer.checkpoint().unwrap();
    producer
        .import_module_artifact(&module, &section.bytes, section.hash)
        .unwrap();
    assert!(producer.views.artifacts.contains_key(&module.index));
    producer.rollback(outer).unwrap();
    assert!(producer.env.decls().len() == 0);
    assert!(!producer.views.artifacts.contains_key(&module.index));

    producer
        .import_module_artifact(&module, &section.bytes, section.hash)
        .unwrap();
    assert_eq!(producer.env.decls().len(), 1);
}

#[test]
fn rolled_back_native_module_reenters_as_a_stand_in() {
    let mut lane = input();
    let module = module(7, "Retry", &[]);
    let checkpoint = begin(&mut lane, &module);
    let prop = lane.t.node(Node::Sort(0));
    let abandoned = axiom(&mut lane, "Abandoned", prop);
    assert!(lane.current_module_is(module.index));
    assert!(lane.declaration_identity(abandoned).is_some());

    lane.rollback_module_artifact(checkpoint).unwrap();
    assert!(!lane.in_module());
    assert_eq!(lane.env.decls().len(), 0);
    assert!(lane.declaration_identity(abandoned).is_none());
    assert!(!lane.views.artifacts.contains_key(&module.index));
    assert!(lane.views.direct_imports.is_empty());
    assert!(lane.views.installed_blocks.is_empty());
    assert_eq!(lane.native_module_name(module.index), Some(module.name));

    let retry = lane.begin_module_artifact(&module).unwrap();
    let prop = lane.t.node(Node::Sort(0));
    let replacement = axiom(&mut lane, "Replacement", prop);
    assert_eq!(lane.declaration_identity(replacement).unwrap().row, 0);
    let section = lane
        .commit_module_artifact(retry, &module, Provenance::StandIn)
        .unwrap();
    assert_eq!(
        lane.views.artifacts[&module.index].provenance,
        Provenance::StandIn
    );
    assert_eq!(lane.views.artifacts[&module.index].hash, section.hash);
}

struct BootstrapImageFile(std::path::PathBuf);

impl BootstrapImageFile {
    fn new() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self(std::env::temp_dir().join(format!(
            "leap-bootstrap-test-{}-{}.image",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        )))
    }

    fn backing(&self, edit: impl FnOnce(&mut [u8])) -> crate::snapshot::Backing {
        struct Aligned(Vec<u64>);
        impl AsRef<[u8]> for Aligned {
            fn as_ref(&self) -> &[u8] {
                bytemuck::cast_slice(&self.0)
            }
        }

        let mut bytes = std::fs::read(&self.0).unwrap();
        edit(&mut bytes);
        let words = bytes
            .chunks_exact(8)
            .map(|chunk| u64::from_le_bytes(chunk.try_into().unwrap()))
            .collect();
        Arc::new(Aligned(words))
    }
}

impl Drop for BootstrapImageFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
fn mapped_bootstrap_restores_import_bindings_and_aliases() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let first = module(4, "First", &[]);
    let sibling = module(2, "Sibling", &[]);
    let stock = |module: &Module<'_>| {
        let mut producer = input();
        producer
            .name_native_module(module.index, module.name)
            .unwrap();
        commit_stock_fixture(&mut producer, module, BOOTSTRAP_FOUNDATION.as_bytes())
            .unwrap()
    };
    let a = stock(&first);
    let b = stock(&sibling);
    let stock_imports = [Import {
        module: first.index,
        hash: a.hash,
    }; 2];
    let dependent = module(6, "Dependent", &stock_imports);
    let mut producer = input();
    producer
        .name_native_module(first.index, first.name)
        .unwrap();
    producer
        .name_native_module(dependent.index, dependent.name)
        .unwrap();
    producer
        .import_module_artifact(&first, &a.bytes, a.hash)
        .unwrap();
    let c = commit_stock_fixture(&mut producer, &dependent, BOOTSTRAP_DEPENDENT.as_bytes())
        .unwrap();
    let sections = [
        (first.index, a.hash),
        (sibling.index, b.hash),
        (dependent.index, c.hash),
    ];
    let mut replay = input();
    for (module, section) in [(&first, &a), (&sibling, &b), (&dependent, &c)] {
        replay
            .name_native_module(module.index, module.name)
            .unwrap();
        assert_eq!(
            replay
                .import_module_artifact(module, &section.bytes, section.hash)
                .unwrap(),
            Provenance::StockBootstrap,
        );
    }
    let file = BootstrapImageFile::new();
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
    let mut mapped = load_bootstrap_mapped(
        file.backing(|_| {}),
        &sections,
        TOOLCHAIN,
        NonZeroUsize::MIN,
    )
    .unwrap();
    let replayed_rows = &replay.views.artifacts[&first.index].rows;
    let mapped_rows = &mapped.views.artifacts[&first.index].rows;
    assert!(matches!(mapped_rows, InstalledRows::Mapped(_)));
    let InstalledRows::Owned { rows, .. } = replayed_rows else {
        panic!("replay should own its tables");
    };
    for table in [Table::Names, Table::Levels, Table::Terms, Table::Declarations] {
        for (index, &id) in rows.table(table).iter().enumerate() {
            let row = Row { slot: 0, index: index as u32 };
            assert_eq!(arena::resolve(row, &Rows::default(), &[mapped_rows], table).unwrap(), id);
        }
        assert!(mapped_rows.get(table, rows.table(table).len()).is_none());
    }
    assert_eq!(mapped_rows.level(0), replayed_rows.level(0));
    assert_eq!(mapped_rows.address(0), replayed_rows.address(0));
    assert_eq!(
        mapped.views.artifacts[&dependent.index].direct,
        [first.index, first.index]
    );
    let theorem = mapped.env.name("Claim.theorem");
    let identity = mapped.declaration_identity(theorem).unwrap();
    assert!(matches!(
        identity.module,
        ModuleIdentity::Native("Dependent")
    ));
    assert_eq!(identity.row, 0);
    let mut reversed = sections;
    reversed.reverse();
    assert!(
        load_bootstrap_mapped(
            file.backing(|_| {}),
            &reversed,
            TOOLCHAIN,
            NonZeroUsize::MIN,
        )
        .is_err()
    );
    assert!(
        load_bootstrap_mapped(file.backing(|_| {}), &sections, [0; 32], NonZeroUsize::MIN,)
            .is_err()
    );
    for provenance in [3, u8::MAX] {
        let backing = file.backing(|bytes| {
            let magic = b"leap-stock-bootstrap";
            let start = bytes
                .windows(magic.len())
                .position(|window| window == magic)
                .unwrap();
            bytes[start + magic.len() + 32 + 4 + 4 + 32] = provenance;
        });
        assert!(load_bootstrap_mapped(backing, &sections, TOOLCHAIN, NonZeroUsize::MIN).is_err());
    }

    let imports = [Import {
        module: sibling.index,
        hash: b.hash,
    }; 2];
    let consumer = module(8, "Consumer", &imports);
    let replayed = begin(&mut replay, &consumer);
    let loaded = begin(&mut mapped, &consumer);
    for lane in [&mut replay, &mut mapped] {
        let claim = lane.env.name("Claim");
        let visible = lane.visible_constant(claim);
        assert_ne!(visible, claim);
        assert_eq!(lane.committed_display_name(visible), claim);
        let identity = lane.declaration_identity(visible).unwrap();
        assert!(matches!(identity.module, ModuleIdentity::Native("Sibling")));
        assert_eq!(identity.row, 0);
        let ty = lane.t.constant(visible, &[]);
        axiom(lane, "UsesSibling", ty);
    }
    let section = replay
        .commit_module_artifact(replayed, &consumer, Provenance::Source)
        .unwrap();
    let mapped_section = mapped
        .commit_module_artifact(loaded, &consumer, Provenance::Source)
        .unwrap();
    assert_eq!(section.bytes, mapped_section.bytes);
    assert_eq!(section.hash, mapped_section.hash);
    let mut importer = load_bootstrap_mapped(
        file.backing(|_| {}),
        &sections,
        TOOLCHAIN,
        NonZeroUsize::MIN,
    )
    .unwrap();
    import(&mut importer, &consumer, &section);
    assert_eq!(importer.count, replay.count);
}

#[test]
fn partial_axiom_views_are_scoped_to_the_importing_module() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};

    let mut producer = input();
    let source = module(1, "Source", &[]);
    let checkpoint = begin(&mut producer, &source);
    let prop = producer.t.node(Node::Sort(0));
    let claim = axiom(&mut producer, "Claim", prop);
    let ty = producer.t.constant(claim, &[]);
    let name = producer.env.name("loop");
    let value = producer.t.constant(name, &[]);
    let signature = Signature { name, params: vec![], ty };
    producer.declare(Declaration::Definition {
        signature, value, hints: Hints::Opaque, safety: Safety::Partial,
    }).unwrap();
    let section = producer.commit_module_artifact(checkpoint, &source, Provenance::Source).unwrap();
    let sections = [(source.index, section.hash)];

    let file = BootstrapImageFile::new();
    write_bootstrap(&producer, &file.0, &sections, TOOLCHAIN).unwrap();
    let mapped = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
    let mut replayed = input();
    import(&mut replayed, &source, &section);

    for mut lane in [producer, mapped, replayed] {
        let imports = [Import { module: source.index, hash: section.hash }];
        let name = lane.env.name("loop");
        let ty = lane.env.get(name).unwrap().ty;
        assert!(lane.env.get(name).unwrap().partial);
        let axioms = [(source.index, name)];
        let public = Module { partial_axioms: &axioms, ..module(2, "Public", &imports) };
        let outer = begin(&mut lane, &public);
        let d = lane.env.get(name).unwrap();
        assert!(matches!(d.kind, Kind::Axiom) && d.unsafe_ && !d.partial);
        let value = lane.t.constant(name, &[]);
        let downstream = lane.env.name("downstream");
        let inner = lane.checkpoint().unwrap();
        let proof = Declaration::Theorem {
            signature: Signature { name: downstream, params: vec![], ty },
            value,
        };
        let error = lane.declare(proof).and_then(|()| lane.flush()).unwrap_err().to_string();
        assert!(error.contains("it uses unsafe declaration 'loop'"), "{error}");
        lane.rollback(inner).unwrap();
        let use_partial = || Declaration::Definition {
            signature: Signature { name: downstream, params: vec![], ty },
            value, hints: Hints::Opaque, safety: Safety::Partial,
        };
        let inner = lane.checkpoint().unwrap();
        let error = lane.declare(use_partial()).unwrap_err().to_string();
        assert!(error.contains("it uses unsafe declaration 'loop'"), "{error}");
        lane.rollback(inner).unwrap();
        assert!(lane.env.get(name).unwrap().unsafe_);
        lane.commit_module_artifact(outer, &public, Provenance::Source).unwrap();
        assert!(lane.env.get(name).unwrap().partial);

        let private = module(3, "Private", &imports);
        let checkpoint = begin(&mut lane, &private);
        lane.declare(use_partial()).unwrap();
        let private_section = lane.commit_module_artifact(checkpoint, &private, Provenance::Source).unwrap();

        // Replaying a section under the public view must recheck its use of the import.
        let mut check = input();
        import(&mut check, &source, &section);
        check.name_native_module(private.index, private.name).unwrap();
        let axioms = [(source.index, check.env.name("loop"))];
        let exported = Module { partial_axioms: &axioms, ..private };
        let error = check.import_module_artifact(&exported, &private_section.bytes, private_section.hash)
            .unwrap_err().to_string();
        assert!(error.contains("it uses unsafe declaration 'loop'"), "{error}");
        assert!(check.env.get(axioms[0].1).unwrap().partial);
    }
}

#[test]
fn mapped_dependency_image_retains_mixed_section_provenance() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};

    let mut producer = input();
    let stock = module(4, "Stock", &[]);
    producer
        .name_native_module(stock.index, stock.name)
        .unwrap();
    let stock_section = commit_stock_fixture(&mut producer, &stock, BOOTSTRAP_FOUNDATION.as_bytes())
        .unwrap();

    let stock_imports = [Import { module: stock.index, hash: stock_section.hash }];
    let source = module(1, "Source", &stock_imports);
    let checkpoint = begin(&mut producer, &source);
    let claim = producer.env.name("Claim");
    let claim = producer.visible_constant(claim);
    let ty = producer.t.constant(claim, &[]);
    axiom(&mut producer, "SourceProof", ty);
    let source_section = producer
        .commit_module_artifact(checkpoint, &source, Provenance::Source)
        .unwrap();

    let source_imports = [Import { module: source.index, hash: source_section.hash }];
    let stand_in = module(7, "StandIn", &source_imports);
    let checkpoint = begin(&mut producer, &stand_in);
    let prop = producer.t.node(Node::Sort(0));
    axiom(&mut producer, "StandInClaim", prop);
    let stand_in_section = producer
        .commit_module_artifact(checkpoint, &stand_in, Provenance::StandIn)
        .unwrap();

    let committed = [
        (&stock, &stock_section, Provenance::StockBootstrap),
        (&source, &source_section, Provenance::Source),
        (&stand_in, &stand_in_section, Provenance::StandIn),
    ];
    let sections = committed.map(|(module, section, _)| (module.index, section.hash));
    let mut replay = input();
    for (module, _, _) in committed {
        replay
            .name_native_module(module.index, module.name)
            .unwrap();
    }
    for (module, section, provenance) in committed {
        assert_eq!(
            replay
                .import_module_artifact(module, &section.bytes, section.hash)
                .unwrap(),
            provenance,
        );
    }

    let file = BootstrapImageFile::new();
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
    let mapped = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN)
        .unwrap();
    for (module, section, provenance) in committed {
        let installed = &mapped.views.artifacts[&module.index];
        assert_eq!(installed.hash, section.hash);
        assert_eq!(installed.provenance, provenance);
        assert_eq!(installed.direct, replay.views.artifacts[&module.index].direct);
        assert!(matches!(&installed.rows, InstalledRows::Mapped(_)));
    }
}

#[test]
fn bootstrap_replay_resolves_literal_support_from_earlier_blocks() {
    let module = module(1, "StringLiterals", &[]);
    let mut producer = input();
    producer.name_native_module(module.index, module.name).unwrap();
    let fragment = include_bytes!("../../verification/counterexamples/string-ordinary.ndjson");
    let section = commit_stock_fixture(&mut producer, &module, fragment).unwrap();

    let mut reader = input();
    reader.name_native_module(module.index, module.name).unwrap();
    assert_eq!(
        reader.import_module_artifact(&module, &section.bytes, section.hash).unwrap(),
        Provenance::StockBootstrap,
    );
    let literal = reader.env.get(reader.env.name_map()["literal1"]).unwrap();
    let Kind::Definition { value, .. } = literal.kind else {
        panic!("the literal declaration is a definition");
    };
    assert!(matches!(&reader.t.nodes[value as usize], Node::Str(s) if s.as_str() == "abc"));
}

#[test]
fn a_term_table_literal_requires_its_support_package_even_when_no_root_reaches_it() {
    let module = module(1, "MissingLiteralSupport", &[]);
    let mut section = Writer::default();
    manifest::write(
        &mut section,
        module.name,
        &module.toolchain,
        Provenance::Source,
        &[],
        &[],
    )
    .unwrap();
    section.count(0).unwrap(); // names
    section.count(0).unwrap(); // levels
    section.count(0).unwrap(); // declaration blocks
    section.count(1).unwrap(); // terms
    section.byte(9);
    section.blob(b"orphan").unwrap();

    let mut reader_input = input();
    reader_input.name_native_module(module.index, module.name).unwrap();
    let error = reader_input
        .import_module_artifact(&module, &section.bytes, section_hash(&section.bytes))
        .unwrap_err();
    assert!(error.to_string().contains("missing literal support"), "{error}");
    assert!(!reader_input.views.artifacts.contains_key(&module.index));
}

fn declare_pinned_add(input: &mut Input) {
    use crate::ingest::decode;
    use crate::parse::{flag, uint};

    let mut doc = crate::json::Document::default();
    for line in include_str!("../nat_reference/v4.35.0.ndjson").lines().skip(1) {
        let record = decode(&mut doc, line).unwrap();
        let Some(v) = input.commit_term(record).unwrap() else { continue };
        if let Some(block) = v.get("inductive") {
            let make_signature = |d| {
                let d = input.base_decl(d, Kind::Axiom).unwrap();
                Signature {name: d.name, params: d.params, ty: d.ty}
            };
            let mut types = block.field("types").unwrap().elements().unwrap();
            let Some(record) = types.next() else { continue };
            let signature = make_signature(record);
            if !["Nat", "PProd", "PUnit"].contains(&input.env.names()[signature.name as usize].as_ref()) {
                continue;
            }
            assert!(types.next().is_none());
            let constructors = block.field("ctors").unwrap().elements().unwrap().map(|ctor| {
                Constructor {
                    signature: make_signature(ctor),
                    fields: uint(ctor, "numFields").unwrap() as u32,
                    unsafe_: flag(ctor, "isUnsafe").unwrap(),
                }
            }).collect();
            input.declare(Declaration::Inductive(InductiveBlock {
                params: uint(record, "numParams").unwrap() as u32,
                types: vec![Inductive {
                    signature,
                    indices: uint(record, "numIndices").unwrap() as u32,
                    constructors,
                    unsafe_: flag(record, "isUnsafe").unwrap(),
                }],
            })).unwrap();
        } else if let Some(definition) = v.get("def") {
            let d = input.base_decl(definition, Kind::Axiom).unwrap();
            if !["Nat.add", "Nat.add._f", "Nat.add.match_1", "Nat.below", "Nat.brecOn",
                "Nat.brecOn.go", "Nat.casesOn"].contains(&input.env.names()[d.name as usize].as_ref()) {
                continue;
            }
            let value = input.expr(definition.field("value").unwrap()).unwrap();
            let hint = definition.field("hints").unwrap();
            let hints = match hint.as_str().ok().as_deref() {
                Some("abbrev") => Hints::Abbrev,
                Some("opaque") => Hints::Opaque,
                _ => Hints::Regular(uint(hint, "regular").unwrap() as u32),
            };
            assert_eq!(definition.field("safety").unwrap().as_str().unwrap().as_ref(), "safe");
            input.declare(Declaration::Definition {
                signature: Signature {name: d.name, params: d.params, ty: d.ty},
                value,
                hints,
                safety: Safety::Safe,
            }).unwrap();
        }
    }
    input.flush().unwrap();
}

#[test]
fn pinned_nat_add_authorizes_with_its_helper_under_a_copy_name() {
    let unrelated = module(1, "OtherArithmetic", &[]);
    let pinned = module(2, "PinnedArithmetic", &[]);
    let mut other = input();
    let other_checkpoint = begin(&mut other, &unrelated);
    let prop = other.t.node(Node::Sort(0));
    axiom(&mut other, "Nat.add._f", prop);
    let other_section = other
        .commit_module_artifact(other_checkpoint, &unrelated, Provenance::Source)
        .unwrap();

    let mut writer = input();
    let checkpoint = begin(&mut writer, &pinned);
    declare_pinned_add(&mut writer);
    let writer_add = writer.env.name_map()["Nat.add"];
    assert!(crate::native::authorized(&writer.t, &writer.env, &crate::synthetic::Context::LIVE, writer_add));
    let section = writer
        .commit_module_artifact(checkpoint, &pinned, Provenance::Source)
        .unwrap();

    let mut control = input();
    let _ = control.env.name("unrelatedHandlePadding");
    import(&mut control, &pinned, &section);
    let control_add = control.env.name_map()["Nat.add"];
    assert_ne!(control_add, writer_add);
    assert!(crate::native::authorized(&control.t, &control.env, &crate::synthetic::Context::LIVE, control_add));

    let mut receiver = input();
    let _ = receiver.env.name("unrelatedHandlePadding");
    import(&mut receiver, &unrelated, &other_section);
    import(&mut receiver, &pinned, &section);
    let receiver_add = receiver.env.name_map()["Nat.add"];
    let copy = receiver.env.name_map()["Nat.add._f._leap_copy.#1"];
    assert!(matches!(receiver.env.get(copy).unwrap().kind, Kind::Definition { .. }));
    assert!(crate::native::authorized(&receiver.t, &receiver.env, &crate::synthetic::Context::LIVE, receiver_add));
}

/// What a restage must keep of `input`: every name (key and display), level, node and declaration, and the views'
/// copies, by handle.
fn contents(input: &Input) -> (Vec<String>, Vec<String>, Vec<String>, Vec<String>, String) {
    let names = (0..input.env.names().len()).map(|i| format!("{:?} {}", input.env.name_keys()[i], input.env.names()[i])).collect();
    let levels = (0..input.t.u.levels.len()).map(|i| format!("{:?}", input.t.u.levels[i])).collect();
    let nodes = (0..input.t.nodes.len()).map(|i| format!("{:?}", input.t.nodes[i])).collect();
    let mut decls: Vec<String> = input.env.decls().iter().map(|(n, d)| format!("{n} {d:?}")).collect();
    decls.sort();
    (names, levels, nodes, decls, format!("{:?}", input.copies()))
}

/// Module `module`, over its imports already installed, with an axiom `display` of the type `Alias`.
fn holds_alias(input: &mut Input, module: &Module<'_>, display: &str) -> Section {
    let checkpoint = begin(input, module);
    let alias = input.env.name("Alias");
    let alias = input.visible_constant(alias);
    let ty = input.t.constant(alias, &[]);
    axiom(input, display, ty);
    input
        .commit_module_artifact(checkpoint, module, Provenance::Source)
        .unwrap()
}

#[test]
fn a_restaged_replay_is_the_replay() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let dependent_module = module(2, "Dependent", &over_f);
    let d = dependent(&mut producer, &dependent_module);
    let over_d = [Import { module: 2, hash: d.hash }];
    let holder = module(3, "Holder", &over_d);
    let e = holds_alias(&mut producer, &holder, "AliasHolds");
    let over_e = [Import { module: 3, hash: e.hash }];
    let checked = module(4, "Checked", &over_e);
    let modules = [(&foundation_module, &f), (&dependent_module, &d), (&holder, &e)];

    // Every section replayed into one input.
    let mut replay = input();
    for (module, section) in modules {
        import(&mut replay, module, section);
    }
    let installed = replay.count;
    let before_check = contents(&replay);
    let replayed = holds_alias(&mut replay, &checked, "AliasAgain");

    // The same sections, with the input written as an image and loaded back after the first and after the second:
    // the second image is written over the first's mapped rows and the second section's replayed ones.
    // As a build does, every module is named before any section comes, and a loaded image names again those it lacks.
    let files = [BootstrapImageFile::new(), BootstrapImageFile::new()];
    let named = [&foundation_module, &dependent_module, &holder, &checked];
    let mut restaged = input();
    for module in named {
        restaged.name_native_module(module.index, module.name).unwrap();
    }
    let mut sections = Vec::new();
    for (i, (module, section)) in modules.into_iter().enumerate() {
        assert_eq!(restaged.import_module_artifact(module, &section.bytes, section.hash).unwrap(), Provenance::Source);
        sections.push((module.index, section.hash));
        if let Some(file) = files.get(i) {
            write_bootstrap(&restaged, &file.0, &sections, TOOLCHAIN).unwrap();
            restaged = load_bootstrap_mapped(file.backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
            assert!(matches!(restaged.views.artifacts[&module.index].rows, InstalledRows::Mapped(_)));
            for later in &named[i + 1..] {
                restaged.name_native_module(later.index, later.name).unwrap();
            }
        }
    }
    assert!(matches!(restaged.views.artifacts[&holder.index].rows, InstalledRows::Owned { .. }));
    assert_eq!(restaged.count, installed);
    // The replay's contents, its theorem's identity included, are the restaged input's, before and after the check.
    assert!(replay.env.decls().iter().any(|(_, d)| d.identity.is_some()));
    assert_eq!(contents(&restaged), before_check);
    let checkpoint = restaged.begin_module_artifact(&checked).unwrap();
    let alias = restaged.env.name("Alias");
    let alias = restaged.visible_constant(alias);
    let ty = restaged.t.constant(alias, &[]);
    axiom(&mut restaged, "AliasAgain", ty);
    let restaged_section = restaged.commit_module_artifact(checkpoint, &checked, Provenance::Source).unwrap();
    assert_eq!(restaged_section.bytes, replayed.bytes);
    assert_eq!(restaged_section.hash, replayed.hash);
    assert_eq!(restaged.count, replay.count);
    assert_eq!(contents(&restaged), contents(&replay));
    for name in ["Claim", "Claim.proof", "Alias", "AliasProof", "AliasHolds", "AliasAgain", "Witness", "Witness.intro", "Witness.rec"] {
        let (a, b) = (replay.env.name(name), restaged.env.name(name));
        let (a, b) = (replay.visible_constant(a), restaged.visible_constant(b));
        assert_eq!(replay.declaration_identity(a).unwrap(), restaged.declaration_identity(b).unwrap(), "{name}");
    }
}

#[test]
fn a_restage_refuses_an_open_checkpoint_and_an_entered_module() {
    use crate::snapshot::write_bootstrap;
    let mut replay = input();
    let foundation_module = module(1, "Foundation", &[]);
    let mut producer = input();
    let f = foundation(&mut producer, &foundation_module);
    import(&mut replay, &foundation_module, &f);
    let sections = [(foundation_module.index, f.hash)];
    let file = BootstrapImageFile::new();
    let checkpoint = replay.checkpoint().unwrap();
    assert!(write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).is_err());
    replay.enter_module(9, "Open", &[1]).unwrap();
    assert!(write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).is_err());
    replay.rollback(checkpoint).unwrap();
    write_bootstrap(&replay, &file.0, &sections, TOOLCHAIN).unwrap();
}

/// Module `module`, over `Foundation`, with a theorem of display name `eagerReduce` (a builtin's): under its own name
/// when nothing it sees declares the name, else under a fresh copy.
fn eager_reduce(input: &mut Input, module: &Module<'_>) -> Section {
    let checkpoint = begin(input, module);
    let claim = input.env.name("Claim");
    let claim = input.visible_constant(claim);
    let ty = input.t.constant(claim, &[]);
    let proof = input.env.name("Claim.proof");
    let proof = input.visible_constant(proof);
    let value = input.t.constant(proof, &[]);
    let display = input.env.name(crate::nbe::EAGER_REDUCE_NAME);
    let name = input.declaration_name(display);
    input.declare(Declaration::Theorem { signature: Signature { name, params: vec![], ty }, value }).unwrap();
    input.commit_module_artifact(checkpoint, module, Provenance::Source).unwrap()
}

/// The builtin `eagerReduce` a check in `module` (over its imports, installed) sees, by its spelling, once the module
/// declares `eagerReduce` itself and then an axiom; and the module's commit, which a section relocating a builtin
/// refuses.
fn builtin_seen(input: &mut Input, module: &Module<'_>) -> (Option<String>, std::result::Result<Section, String>) {
    let checkpoint = input.begin_module_artifact(module).unwrap();
    let claim = input.env.name("Claim");
    let claim = input.visible_constant(claim);
    let ty = input.t.constant(claim, &[]);
    let proof = input.env.name("Claim.proof");
    let proof = input.visible_constant(proof);
    let value = input.t.constant(proof, &[]);
    let display = input.env.name(crate::nbe::EAGER_REDUCE_NAME);
    let copy = input.declaration_name(display);
    assert_ne!(copy, display, "a module not importing the builtin's owner mints a copy of its name");
    input.declare(Declaration::Theorem { signature: Signature { name: copy, params: vec![], ty }, value }).unwrap();
    let user = axiom(input, "user", ty);
    let job = input.jobs.iter().find(|job| job.decl.name == user).unwrap();
    let seen = job.context.get(crate::nbe::EAGER_REDUCE_NAME).map(|n| input.env.names()[n as usize].to_string());
    (seen, input.commit_module_artifact(checkpoint, module, Provenance::Source).map_err(|e| e.to_string()))
}

/// `Owner` declares the builtin's name; `Minter`, checked over `Foundation` alone, mints a copy of it and routes its
/// spelling to the copy, so it has no builtin `eagerReduce`. Over a replay restaged after each import, it routes alike
/// and its commit has the same outcome as over the replay alone.
#[test]
fn a_restaged_replay_keeps_a_route_to_a_minted_copy() {
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }];
    let owner = module(2, "Owner", &over_f);
    let o = eager_reduce(&mut producer, &owner);
    let minter = module(3, "Minter", &over_f);
    let modules = [(&foundation_module, &f), (&owner, &o)];

    let mut replay = input();
    for (module, section) in modules {
        import(&mut replay, module, section);
    }
    replay.name_native_module(minter.index, minter.name).unwrap();
    let (seen, replayed) = builtin_seen(&mut replay, &minter);
    assert_eq!(seen, None, "the minter's spelling routes to its copy");

    let named = [&foundation_module, &owner, &minter];
    let mut restaged = input();
    for module in named {
        restaged.name_native_module(module.index, module.name).unwrap();
    }
    let files = [BootstrapImageFile::new(), BootstrapImageFile::new()];
    let mut sections = Vec::new();
    for (i, (module, section)) in modules.into_iter().enumerate() {
        assert_eq!(restaged.import_module_artifact(module, &section.bytes, section.hash).unwrap(), Provenance::Source);
        sections.push((module.index, section.hash));
        write_bootstrap(&restaged, &files[i].0, &sections, TOOLCHAIN).unwrap();
        restaged = load_bootstrap_mapped(files[i].backing(|_| {}), &sections, TOOLCHAIN, NonZeroUsize::MIN).unwrap();
        for later in &named[i + 1..] {
            restaged.name_native_module(later.index, later.name).unwrap();
        }
    }
    let (restaged_seen, restaged_commit) = builtin_seen(&mut restaged, &minter);
    assert_eq!(restaged_seen, seen);
    assert!(replayed.as_ref().is_err_and(|e| e.contains("relocate a reserved or builtin declaration")), "{:?}", replayed.as_ref().err());
    assert_eq!(restaged_commit.map(|s| (s.bytes, s.hash)), replayed.map(|s| (s.bytes, s.hash)));
}

/// A writer may name modules it has not installed (`bootstrap_layout_writable`); its image records the installed ones,
/// and a reader takes exactly those (`bootstrap_layout_matches`). It refuses an expectation naming a module the image
/// lacks or leaving out one it has, and a registry whose module holds fewer declaration rows than the image owns to it.
#[test]
fn a_reader_takes_exactly_the_modules_and_rows_an_image_records() {
    use crate::flat::{BOOTSTRAP, Data, Image};
    use crate::snapshot::{load_bootstrap_mapped, write_bootstrap};
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let dependent_module = module(2, "Dependent", &over_f);
    let d = dependent(&mut producer, &dependent_module);
    let later = module(3, "Later", &[]);
    let mut writer = input();
    for module in [&foundation_module, &dependent_module, &later] {
        writer.name_native_module(module.index, module.name).unwrap();
    }
    for (module, section) in [(&foundation_module, &f), (&dependent_module, &d)] {
        writer.import_module_artifact(module, &section.bytes, section.hash).unwrap();
    }
    let sections = [(1, f.hash), (2, d.hash)];
    let file = BootstrapImageFile::new();
    write_bootstrap(&writer, &file.0, &sections, TOOLCHAIN).unwrap();
    let load = |backing, sections: &[(u32, Digest)]| load_bootstrap_mapped(backing, sections, TOOLCHAIN, NonZeroUsize::MIN);
    assert!(load(file.backing(|_| {}), &sections).is_ok());
    assert!(load(file.backing(|_| {}), &[(1, f.hash), (2, d.hash), (3, d.hash)]).is_err(), "a module the image lacks");
    assert!(load(file.backing(|_| {}), &sections[..1]).is_err(), "a module the image has, left out");
    // `Dependent`'s declaration rows (`Alias`, `AliasProof`, 44 bytes each) end the registry, after their count.
    let image = Image::load(file.backing(|_| {}), (0, 0)).unwrap();
    let Data::Loaded(_, registry) = &image.sections[BOOTSTRAP - 1] else { panic!("a loaded registry") };
    let count = registry.end - 2 * 44 - 4;
    let short = file.backing(|bytes| bytes[count..count + 4].copy_from_slice(&1u32.to_le_bytes()));
    assert!(load(short, &sections).is_err(), "a registry holding fewer rows than the image owns to the module");
}

/// A bootstrap image of `Foundation` and `Dependent` replayed, with its kernel ABI fingerprint zeroed (the header's word
/// after the hash name): the format a restage writes, which an encoder change keeps or changes on purpose.
#[test]
fn a_bootstrap_image_has_its_golden_digest() {
    use crate::snapshot::write_bootstrap;
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let over_f = [Import { module: 1, hash: f.hash }; 2];
    let dependent_module = module(2, "Dependent", &over_f);
    let d = dependent(&mut producer, &dependent_module);
    let mut replay = input();
    for (module, section) in [(&foundation_module, &f), (&dependent_module, &d)] {
        import(&mut replay, module, section);
    }
    let file = BootstrapImageFile::new();
    write_bootstrap(&replay, &file.0, &[(1, f.hash), (2, d.hash)], TOOLCHAIN).unwrap();
    let mut bytes = std::fs::read(&file.0).unwrap();
    bytes[40..48].fill(0);
    assert_eq!(blake3::hash(&bytes).to_hex().as_str(), "0f69f208e72612cab3ae1544e40a43edb53fef18802b16439d673c3913f3cbc6");
}

/// The writer's layout check refuses an input with a module view entered, whatever else holds.
#[test]
fn an_entered_module_view_refuses_the_writers_layout() {
    let mut producer = input();
    let foundation_module = module(1, "Foundation", &[]);
    let f = foundation(&mut producer, &foundation_module);
    let mut replay = input();
    import(&mut replay, &foundation_module, &f);
    let sections = [(1, f.hash)];
    let checkpoint = replay.checkpoint().unwrap();
    assert!(replay.bootstrap_layout_writable(&sections), "an open checkpoint alone leaves the layout as it is");
    replay.enter_module(9, "Open", &[1]).unwrap();
    assert!(!replay.bootstrap_layout_writable(&sections));
    replay.rollback(checkpoint).unwrap();
}
