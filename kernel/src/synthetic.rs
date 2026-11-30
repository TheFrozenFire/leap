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

/// The spellings checking resolves besides the arithmetic packages' group members.
#[cfg(test)]
pub(crate) const FIXED: [&str; 25] = [
    // `nbe::Known`.
    "Nat", "Nat.zero", "Nat.succ", "String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil", "List.cons",
    "Bool.true", "Bool.false", crate::nbe::EAGER_REDUCE_NAME, "And",
    // The reserved signatures (`builtins::expected_type`) and the quotient's prerequisites.
    "True", "Bool", "Eq", "Nonempty", "Iff", "Quot", "Quot.mk",
    // The binder annotation gadgets (`inductive::Gadgets`).
    "outParam", "semiOutParam", "optParam", "autoParam",
];

/// Every spelling a check resolves, sorted: [`FIXED`]'s and the members of the pinned arithmetic packages' declaration
/// groups of several members, which `native::matches` looks up when a term reaches another member of their group
/// (`native::spellings_are_the_fixed_ones_and_the_packages_group_members`). A spelling is compared by display string
/// (`Environment::name_map`), which names one structural name only for strings like these: dotted components, none
/// empty, without the `«»` quoting or the `#` of numeric components (`a_spelling_displays_one_structural_name`).
pub(crate) const SPELLINGS: [&str; 120] = [
    "Acc", "Acc.intro", "Acc.rec", "Add", "Add.mk", "Add.rec", "And", "And.intro", "And.rec", "BEq", "BEq.mk",
    "BEq.rec", "Bool", "Bool.false", "Bool.rec", "Bool.true", "Char", "Char.ofNat", "Decidable", "Decidable.intro",
    "Decidable.isFalse", "Decidable.isTrue", "Decidable.rec", "Div", "Div.mk", "Div.rec", "Eq", "Eq.rec", "Eq.refl",
    "Exists", "Exists.intro", "Exists.rec", "False", "False.rec", "HAdd", "HAdd.mk", "HAdd.rec", "HDiv", "HDiv.mk",
    "HDiv.rec", "HEq", "HEq.rec", "HEq.refl", "HMod", "HMod.mk", "HMod.rec", "HMul", "HMul.mk", "HMul.rec", "HSub",
    "HSub.mk", "HSub.rec", "Iff", "Iff.intro", "Iff.rec", "LE", "LE.mk", "LE.rec", "LT", "LT.mk", "LT.rec", "List",
    "List.cons", "List.nil", "Mod", "Mod.mk", "Mod.rec", "Mul", "Mul.mk", "Mul.rec", "Nat", "Nat.le", "Nat.le.below",
    "Nat.le.below.rec", "Nat.le.below.refl", "Nat.le.below.step", "Nat.le.rec", "Nat.le.refl", "Nat.le.step",
    "Nat.rec", "Nat.succ", "Nat.zero", "Nonempty", "OfNat", "OfNat.mk", "OfNat.rec", "Or", "Or.inl", "Or.inr",
    "Or.rec", "PProd", "PProd.mk", "PProd.rec", "PSigma", "PSigma.mk", "PSigma.rec", "PUnit", "PUnit.rec",
    "PUnit.unit", "Quot", "Quot.mk", "String", "String.ofList", "Sub", "Sub.mk", "Sub.rec", "True", "True.intro",
    "True.rec", "WellFounded", "WellFounded.intro", "WellFounded.rec", "WellFoundedRelation", "WellFoundedRelation.mk",
    "WellFoundedRelation.rec", "autoParam", "eagerReduce", "optParam", "outParam", "semiOutParam",
];

/// The position of spelling `text` in [`SPELLINGS`].
fn position(text: &str) -> Option<usize> {
    SPELLINGS.binary_search(&text).ok()
}

/// Whether installing declaration `n` can change how a spelling resolves: it is spelled as one. A spelling resolves
/// only to the declaration spelled exactly so, never to a copy, and the routes of the module views have their own
/// generation (`Input::context`).
pub(crate) fn is_spelling(env: &Environment, n: Name) -> bool {
    env.names().try_get(n as usize).is_some_and(|text| position(text).is_some())
}

/// How each spelling resolves, by its position in [`SPELLINGS`].
pub(crate) type Resolutions = [Option<Name>; SPELLINGS.len()];

/// How every spelling resolves in one context, and the context's generation, which a later context shares exactly
/// when it resolves every spelling alike and no mask or rollback came between. [`Context::LIVE`] instead resolves each
/// spelling as the environment names it when it is looked up: the parser's, which checks packages and reserved
/// signatures while it installs them, and never a job's (`check_declaration` refuses it).
pub(crate) struct Context {
    pub(crate) generation: u64,
    names: Resolutions,
    known: crate::nbe::Known,
    live: bool,
}

impl Context {
    /// Resolution in the environment as it is at each lookup.
    pub(crate) const LIVE: Context = Context { generation: 0, names: [None; SPELLINGS.len()], known: crate::nbe::Known::NONE, live: true };
    pub(crate) fn new(generation: u64, names: Resolutions) -> Self {
        let known = crate::nbe::Known::resolved(|text| position(text).and_then(|i| names[i]));
        Self { generation, names, known, live: false }
    }
    /// Whether this is [`Context::LIVE`].
    pub(crate) fn live(&self) -> bool {
        self.live
    }
    pub(crate) fn resolves_as(&self, names: &Resolutions) -> bool {
        self.names == *names
    }
    #[cfg(test)]
    pub(crate) fn get(&self, text: &str) -> Option<Name> {
        position(text).and_then(|i| self.names[i])
    }
}

/// The declaration that spelling `text` names for a check in `context`: as the job's context resolves it; in
/// [`Context::LIVE`], the name `text` spells in `env`.
pub(crate) fn resolve(env: &Environment, context: &Context, text: &str) -> Option<Name> {
    let i = position(text);
    debug_assert!(i.is_some(), "unregistered spelling {text}");
    if context.live {
        env.name_map().get(text).copied()
    } else {
        i.and_then(|i| context.names[i])
    }
}

/// The builtins as a check in `context` resolves them (`resolve`).
pub(crate) fn known(env: &Environment, context: &Context) -> crate::nbe::Known {
    if context.live {
        crate::nbe::Known::resolved(|text| env.name_map().get(text).copied())
    } else {
        context.known
    }
}

/// The declaration spelling `text` names for a check in `context`, for a term the check constructs: an unknown
/// constant when a name `text` spells exists but the context does not resolve it.
pub(crate) fn require(env: &Environment, context: &Context, text: &str) -> Result<Name> {
    resolve(env, context, text).ok_or_else(|| match env.name_map().get(text) {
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
        for spelling in super::SPELLINGS {
            assert!(!spelling.contains(['«', '»', '#']), "{spelling}");
            assert!(spelling.split('.').all(|part| !part.is_empty()), "{spelling}");
        }
    }

    /// Every builtin `nbe::Known` resolves is a spelling: one that were not would be absent in a job's context and
    /// present on the parser.
    #[test]
    fn every_known_builtin_is_a_spelling() {
        crate::nbe::Known::resolved(|text| {
            assert!(super::SPELLINGS.binary_search(&text).is_ok(), "{text}");
            None
        });
    }

    /// [`SPELLINGS`] is sorted and has no spelling twice, as its binary search needs.
    #[test]
    fn spellings_are_sorted_and_distinct() {
        assert!(super::SPELLINGS.windows(2).all(|w| w[0] < w[1]));
    }
}
