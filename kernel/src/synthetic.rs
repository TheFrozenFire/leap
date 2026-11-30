//! Declarations that checking finds by their spelling rather than through submitted syntax: the builtins
//! (`nbe::Known`), the reserved signatures, the binder annotation gadgets, the quotient's prerequisites and the
//! members of the pinned arithmetic packages' groups that matching looks up by spelling (`native`). Everything else
//! a check reads it reaches from the submitted terms, whose installation walk admitted only earlier declarations.
//!
//! A check job resolves spellings in the context captured when it was queued: the declarations installed before its
//! own that the module view then saw and routed the spelling to (`Input::context`). A store's values may depend on
//! these answers, including on a spelling being unresolved, so a store serves only the jobs of one context
//! generation.

use crate::check::Result;
use crate::env::Environment;
use crate::term::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::sync::{Arc, OnceLock};

/// The spellings checking resolves besides the arithmetic packages' group members.
const FIXED: [&str; 25] = [
    // `nbe::Known`.
    "Nat", "Nat.zero", "Nat.succ", "String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil", "List.cons",
    "Bool.true", "Bool.false", crate::nbe::EAGER_REDUCE_NAME, "And",
    // The reserved signatures (`builtins::expected_type`) and the quotient's prerequisites.
    "True", "Bool", "Eq", "Nonempty", "Iff", "Quot", "Quot.mk",
    // The binder annotation gadgets (`inductive::Gadgets`).
    "outParam", "semiOutParam", "optParam", "autoParam",
];

/// Every spelling a check resolves. A spelling is compared by display string (`Environment::name_map`), which names
/// one structural name only for strings like these: dotted components, none empty, without the `«»` quoting or the `#`
/// of numeric components (`a_spelling_displays_one_structural_name`).
/// Whether the kernel recognizes a declaration of name `n` by its spelling, so that an import root's input never
/// declares it at its exact key: a spelling a context resolves ([`spellings`]) or a name an artifact cannot relocate
/// ([`crate::builtins::fixed_artifact_name`]: the reserved shapes and quotients, literal support, the named reductions).
pub(crate) fn is_protected(env: &Environment, n: Name) -> bool {
    env.names().try_get(n as usize).is_some_and(|text| {
        crate::builtins::fixed_artifact_name(text.as_ref()) || spellings().contains(text.as_ref())
    })
}

pub(crate) fn spellings() -> &'static FxHashSet<Arc<str>> {
    static SPELLINGS: OnceLock<FxHashSet<Arc<str>>> = OnceLock::new();
    SPELLINGS.get_or_init(|| {
        FIXED.iter().chain(&crate::native::GROUP_SPELLINGS).map(|&s| Arc::from(s)).collect()
    })
}

/// Whether installing declaration `n` can change how a spelling resolves: it is spelled as one. A spelling resolves
/// only to the declaration spelled exactly so, never to a copy, and the routes of the module views have their own
/// generation (`Input::context`).
pub(crate) fn is_spelling(env: &Environment, n: Name) -> bool {
    env.names().try_get(n as usize).is_some_and(|text| spellings().contains(text.as_ref()))
}

/// How every spelling resolves in one context, and the context's generation, which a later context shares exactly
/// when it resolves every spelling alike and no mask or rollback came between.
pub(crate) struct Context {
    pub(crate) generation: u64,
    names: FxHashMap<Arc<str>, Name>,
    known: crate::nbe::Known,
}

impl Context {
    pub(crate) fn new(generation: u64, names: FxHashMap<Arc<str>, Name>) -> Self {
        let known = crate::nbe::Known::resolved(|text| names.get(text).copied());
        Self { generation, names, known }
    }
    pub(crate) fn resolves_as(&self, names: &FxHashMap<Arc<str>, Name>) -> bool {
        self.names == *names
    }
    #[cfg(test)]
    pub(crate) fn get(&self, text: &str) -> Option<Name> {
        self.names.get(text).copied()
    }
}

thread_local! {
    /// The context of the check running on this thread.
    static CURRENT: RefCell<Option<Arc<Context>>> = const { RefCell::new(None) };
}

/// `f` with spellings resolved in `context`.
pub(crate) fn with_context<T>(context: &Arc<Context>, f: impl FnOnce() -> T) -> T {
    struct Restore(Option<Arc<Context>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CURRENT.set(self.0.take());
        }
    }
    let _restore = Restore(CURRENT.replace(Some(Arc::clone(context))));
    f()
}

/// The declaration that spelling `text` names for the running check: as its job's context resolves it. On the
/// parser, which checks packages and reserved signatures while it installs them, it is the name `text` spells.
pub(crate) fn resolve(env: &Environment, text: &str) -> Option<Name> {
    debug_assert!(spellings().contains(text), "unregistered spelling {text}");
    CURRENT.with_borrow(|context| match context {
        Some(context) => context.names.get(text).copied(),
        None => env.name_map().get(text).copied(),
    })
}

/// The builtins as the running check resolves them (`resolve`).
pub(crate) fn known(env: &Environment) -> crate::nbe::Known {
    CURRENT.with_borrow(|context| match context {
        Some(context) => context.known,
        None => crate::nbe::Known::resolved(|text| env.name_map().get(text).copied()),
    })
}

/// The declaration spelling `text` names for the running check, for a term the check constructs: an unknown
/// constant when a name `text` spells exists but the check's context does not resolve it.
pub(crate) fn require(env: &Environment, text: &str) -> Result<Name> {
    resolve(env, text).ok_or_else(|| match env.name_map().get(text) {
        Some(&n) => env.unknown_constant(n),
        None => format!("missing literal support: {text}").into(),
    })
}

#[cfg(test)]
mod tests {
    /// Each spelling is dotted components, none empty, without quoting or numeric components, so its display string
    /// is that of exactly one structural name.
    #[test]
    fn a_spelling_displays_one_structural_name() {
        for spelling in super::spellings() {
            assert!(!spelling.contains(['«', '»', '#']), "{spelling}");
            assert!(spelling.split('.').all(|part| !part.is_empty()), "{spelling}");
        }
    }

    /// The names `fixed_artifact_name` accepts today, which the protected names are with the context spellings: 141
    /// in all. Each protected recursor's inductive is protected too.
    const FIXED_ARTIFACT_NAMES: [&str; 45] = [
        "False", "True", "True.intro", "Eq", "Eq.refl", "Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.false", "Bool.true",
        "Nonempty", "Nonempty.intro", "Iff", "Iff.intro", "propext", "Classical.choice", "Quot", "Quot.mk", "Quot.lift",
        "Quot.ind", "Quot.sound", "Lean.trustCompiler", "String", "String.ofList", "Char", "Char.ofNat", "List",
        "List.nil", "List.cons", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.beq",
        "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "eagerReduce",
    ];

    #[test]
    fn protected_names_are_the_spellings_and_the_fixed_artifact_names() {
        use super::*;
        let fixed = FIXED_ARTIFACT_NAMES;
        assert_eq!(fixed.iter().collect::<FxHashSet<_>>().len(), fixed.len());
        assert!(fixed.iter().all(|name| crate::builtins::fixed_artifact_name(name)));
        assert!(spellings().iter().all(|s| crate::builtins::fixed_artifact_name(s) == fixed.contains(&s.as_ref())));
        let protected: FxHashSet<&str> = spellings().iter().map(|s| s.as_ref()).chain(fixed).collect();
        assert_eq!(protected.len(), 141);
        let mut env = Environment::new();
        for &text in &protected {
            let n = env.name(text);
            assert!(is_protected(&env, n), "{text}");
            let recursor = text.rsplit_once('.').filter(|(_, last)| *last == "rec" || last.strip_prefix("rec_").is_some_and(|k| k.parse::<u32>().is_ok()));
            if let Some((parent, _)) = recursor {
                assert!(protected.contains(parent), "{text}");
            }
        }
        for text in ["Nat.foo", "leapX", "Bool.rec.x"] {
            let n = env.name(text);
            assert!(!is_protected(&env, n), "{text}");
        }
    }
}
