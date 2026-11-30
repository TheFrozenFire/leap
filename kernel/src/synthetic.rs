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
/// The names the kernel recognizes a declaration of by its spelling, which an import root's input never declares at
/// their exact keys: every spelling a context resolves ([`spellings`]) and every name an artifact cannot relocate
/// ([`crate::builtins::fixed_artifact_name`]).
pub(crate) fn protected_spellings() -> &'static FxHashSet<Arc<str>> {
    static PROTECTED: OnceLock<FxHashSet<Arc<str>>> = OnceLock::new();
    PROTECTED.get_or_init(|| spellings().iter().cloned().chain(crate::builtins::FIXED_ARTIFACT_NAMES.iter().map(|&s| Arc::from(s))).collect())
}

/// Whether name `n` is one of the [`protected_spellings`].
pub(crate) fn is_protected(env: &Environment, n: Name) -> bool {
    env.names().try_get(n as usize).is_some_and(|text| protected_spellings().contains(text.as_ref()))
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

    /// The protected spellings are exactly the context spellings and the names an artifact cannot relocate, which
    /// `FIXED_ARTIFACT_NAMES` lists as `fixed_artifact_name` accepts them: 141 in all.
    #[test]
    fn protected_spellings_are_the_spellings_and_the_fixed_artifact_names() {
        use super::*;
        let fixed = crate::builtins::FIXED_ARTIFACT_NAMES;
        assert_eq!(fixed.iter().collect::<FxHashSet<_>>().len(), fixed.len());
        assert!(fixed.iter().all(|name| crate::builtins::fixed_artifact_name(name)));
        assert!(spellings().iter().all(|s| crate::builtins::fixed_artifact_name(s) == fixed.contains(&s.as_ref())));
        let union: FxHashSet<Arc<str>> = spellings().iter().cloned().chain(fixed.iter().map(|&s| Arc::from(s))).collect();
        assert_eq!(*protected_spellings(), union);
        assert_eq!(protected_spellings().len(), 141);
    }
}
