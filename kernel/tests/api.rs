//! The library's public handles and declarations also extend a loaded base.
use leap_kernel::{
    declaration::{Declaration, Safety, Signature},
    env::{Hints, Kind},
    parse::Input,
    snapshot,
    term::Node,
};
use std::{num::NonZeroUsize, path::PathBuf};

struct Export(PathBuf);
impl Drop for Export {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(snapshot::path(&self.0));
        let _ = std::fs::remove_file(&self.0);
    }
}

#[test]
fn typed_declarations_extend_a_trusted_base_with_public_api_only() {
    let export =
        Export(std::env::temp_dir().join(format!("leap-typed-api-{}.ndjson", std::process::id())));
    std::fs::write(&export.0, b"typed environment fixture").unwrap();
    let mut input = Input::new(NonZeroUsize::MIN);
    let name = input.env.str_name(0, "PropAlias");
    let one = input.t.succ(0);
    let ty = input.t.node(Node::Sort(one));
    let value = input.t.node(Node::Sort(0));
    input
        .declare(Declaration::Definition {
            signature: Signature {
                name,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    input.flush().unwrap();
    snapshot::write(&input, &export.0).unwrap();
    let mut loaded = snapshot::load(&export.0, NonZeroUsize::MIN).unwrap();
    let dependency = loaded.env.str_name(0, "PropAlias");
    assert_eq!(dependency, name);
    let copy = loaded.env.str_name(0, "CopyAlias");
    let value = loaded.t.constant(dependency, &[]);
    loaded
        .declare(Declaration::Definition {
            signature: Signature {
                name: copy,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
    loaded.flush().unwrap();
    assert!(matches!(
        loaded.env.get(copy).unwrap().kind,
        Kind::Definition { .. }
    ));
    assert_eq!(loaded.count, 2);
}
