//! Declarations that checking finds by their spelling rather than through submitted syntax: the builtins
//! (`nbe::Known`), the reserved signatures, the binder annotation gadgets, the quotient's prerequisites and the
//! members of the pinned arithmetic packages (`native`). Everything else a check reads it reaches from the submitted
//! terms, whose installation walk admitted only earlier declarations.
//!
//! A check job resolves spellings in the context captured when it was queued: the declarations installed before its
//! own, each spelling routed as the module view routes it then (`Input::context`). A store's values may depend on
//! these answers, including on a spelling being unresolved, so a store serves only the jobs of one context
//! generation.

use crate::check::Result;
use crate::env::{Environment, NameKey};
use crate::term::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::sync::{Arc, OnceLock};

/// The spellings checking resolves besides the arithmetic packages' members.
const FIXED: [&str; 25] = [
    // `nbe::Known`.
    "Nat", "Nat.zero", "Nat.succ", "String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil", "List.cons",
    "Bool.true", "Bool.false", crate::nbe::EAGER_REDUCE_NAME, "And",
    // The reserved signatures (`builtins::expected_type`) and the quotient's prerequisites.
    "True", "Bool", "Eq", "Nonempty", "Iff", "Quot", "Quot.mk",
    // The binder annotation gadgets (`inductive::Gadgets`).
    "outParam", "semiOutParam", "optParam", "autoParam",
];

/// Whether spelling `text` is one of [`FIXED`], whose resolution a store's values may depend on. The arithmetic
/// packages' members only authorise native computation, which computes what unfolding the operation's installed
/// definition does.
pub(crate) fn fixed(text: &str) -> bool {
    FIXED.contains(&text)
}

/// Every spelling a check resolves.
pub(crate) fn spellings() -> &'static FxHashSet<Arc<str>> {
    static SPELLINGS: OnceLock<FxHashSet<Arc<str>>> = OnceLock::new();
    SPELLINGS.get_or_init(|| {
        let mut spellings: FxHashSet<Arc<str>> = FIXED.iter().map(|&s| Arc::from(s)).collect();
        spellings.extend(crate::native::reference_spellings());
        spellings
    })
}

/// Whether installing declaration `n` can change how a spelling resolves: its name, or the display name of the copy
/// it is, is one.
pub(crate) fn is_spelling(env: &Environment, n: Name) -> bool {
    let spellings = spellings();
    if spellings.contains(env.names[n as usize].as_ref()) {
        return true;
    }
    if let NameKey::Num(marker, _) = env.name_keys[n as usize]
        && let NameKey::Str(display, part) = &env.name_keys[marker as usize]
        && part.as_ref() == crate::parse::COPY
    {
        return spellings.contains(env.names[*display as usize].as_ref());
    }
    false
}

/// How every spelling resolves in one context. Its generation, which a later context shares exactly when it resolves
/// every [`fixed`] spelling alike and no mask or rollback came between, and its native epoch, which a later context of
/// that generation shares exactly when it resolves every spelling alike.
pub(crate) struct Context {
    pub(crate) generation: u64,
    pub(crate) native_epoch: u64,
    names: FxHashMap<Arc<str>, Name>,
    known: crate::nbe::Known,
}

impl Context {
    pub(crate) fn new(generation: u64, native_epoch: u64, names: FxHashMap<Arc<str>, Name>) -> Self {
        let known = crate::nbe::Known::resolved(|text| names.get(text).copied());
        Self { generation, native_epoch, names, known }
    }
    /// Whether `names` resolves the [`fixed`] spellings, and all spellings, as this context does.
    pub(crate) fn resolves_as(&self, names: &FxHashMap<Arc<str>, Name>) -> (bool, bool) {
        let fixed = FIXED.iter().all(|&text| self.names.get(text) == names.get(text));
        (fixed, fixed && self.names == *names)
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
        None => env.name_map.get(text).copied(),
    })
}

/// The native epoch of the running check's context (0 on the parser).
pub(crate) fn native_epoch() -> u64 {
    CURRENT.with_borrow(|context| context.as_ref().map_or(0, |context| context.native_epoch))
}

/// The builtins as the running check resolves them (`resolve`).
pub(crate) fn known(env: &Environment) -> crate::nbe::Known {
    CURRENT.with_borrow(|context| match context {
        Some(context) => context.known,
        None => crate::nbe::Known::resolved(|text| env.name_map.get(text).copied()),
    })
}

/// The declaration spelling `text` names for the running check, for a term the check constructs: an unknown
/// constant when a name `text` spells exists but the check's context does not resolve it.
pub(crate) fn require(env: &Environment, text: &str) -> Result<Name> {
    resolve(env, text).ok_or_else(|| match env.name_map.get(text) {
        Some(&n) => env.unknown_constant(n),
        None => format!("missing literal support: {text}").into(),
    })
}
