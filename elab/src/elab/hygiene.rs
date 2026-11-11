//! Lean's hygiene (`Init/Prelude`'s macro scopes, `Command.withInitQuotContext`): the quotation context of the
//! running command, `<module>.<idx>._hygCtx`, and its macro-scope counter (`Core.State.nextMacroScope`), from which
//! every hygienic name the build makes takes its scope: `base._@.<module>.<idx>._hygCtx._hyg.<scope>`.
//!
//! A top-level command's context takes as `idx` the hash of its source (`elabCommandTopLevel`), a declaration's the
//! hash of its names (`elabMutualDef`, `elabDeclaration`); either starts its scopes at `firstFrontendMacroScope + 1`
//! and gives the enclosing counter back when it ends. The counter only grows: `Core.SavedState.restore` keeps it, so
//! backtracking keeps the scopes an attempt took.
use super::Elab;
use crate::core::Core;
use crate::name::{Name, Names, Part};
use std::cell::RefCell;

/// `firstFrontendMacroScope + 1`, where a fresh context's counter starts.
const FIRST_SCOPE: u64 = 2;

#[derive(Default)]
struct Quot {
    module: Option<Name>,
    /// The indices the module's contexts have taken (Lean's `usedQuotCtxts`).
    used: rustc_hash::FxHashSet<u32>,
    idx: Option<u32>,
    next: u64,
}

thread_local! {
    static QUOT: RefCell<Quot> = RefCell::new(Quot::default());
    static MACRO_KINDS: RefCell<Option<rustc_hash::FxHashSet<Name>>> = const { RefCell::new(None) };
}

/// The term syntax kinds Lean's builtin macros (`@[builtin_macro]`) expand, which `elabTermAux` tries before their
/// elaborators, each try with a fresh scope.
const BUILTIN_TERM_MACROS: &[&str] = &[
    "Lean.Parser.Term.assert", "Lean.Parser.Term.dbgTrace", "Lean.Parser.Term.forall", "Lean.Parser.Term.letExpr",
    "Lean.Parser.Term.matchExpr", "Lean.Parser.Term.paren", "Lean.Parser.Term.show", "Lean.Parser.Term.structInst",
    "Lean.Parser.Term.suffices", "Lean.Parser.Term.termFor", "Lean.Parser.Term.termReturn", "Lean.Parser.Term.termTry",
    "Lean.Parser.Term.termUnless", "Lean.Parser.Term.tuple", "Lean.Parser.Term.typeAscription",
    "Lean.Parser.Term.unreachable", "Lean.Parser.Term.fun", "Lean.Parser.Term.explicit",
];

/// Lean's `Name.hash`.
pub fn name_hash(names: &Names, n: Name) -> u64 {
    if n.is_anon() {
        return 1723;
    }
    let p = name_hash(names, names.prefix(n));
    let k = match names.part(n) {
        Part::Str(s) => lean_rt::name::string_hash(names.sym_str(s).as_bytes()),
        Part::Num(v) => v,
    };
    lean_rt::name::mix_hash(p, k)
}

/// Lean's `hash` of an `Array Name`.
pub fn names_hash(names: &Names, ns: &[Name]) -> u64 {
    ns.iter().fold(7, |h, &n| lean_rt::name::mix_hash(h, name_hash(names, n)))
}

impl<C: Core> Elab<C> {
    /// Enter a quotation context of `module` with the hint `hint` (`withInitQuotContext`): its index past those the
    /// module has used, its scopes starting afresh. The enclosing context and counter, for `leave_quot_context`.
    fn enter_quot_context(&mut self, hint: u64) -> (Option<u32>, u64) {
        let module = self.module;
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            if q.module != Some(module) {
                *q = Quot { module: Some(module), ..Quot::default() };
            }
            let mut idx = hint as u32;
            while q.used.contains(&idx) {
                idx = idx.wrapping_add(1);
            }
            q.used.insert(idx);
            let outer = (q.idx.replace(idx), q.next);
            q.next = FIRST_SCOPE;
            outer
        })
    }

    /// The top-level command's context, from the hash of its source (`hint`); a command without source keeps the
    /// enclosing one.
    pub(super) fn enter_command_quot_context(&mut self, hint: Option<u64>) {
        match hint {
            Some(h) => {
                self.enter_quot_context(h);
            }
            None => QUOT.with(|q| q.borrow_mut().next = FIRST_SCOPE),
        }
    }

    /// `f` in a declaration's quotation context, `hint` the hash of its names; the enclosing context and counter
    /// after (`withInitQuotContext`'s `finally`).
    pub(super) fn with_decl_quot_context<T>(&mut self, hint: u64, f: impl FnOnce(&mut Self) -> T) -> T {
        let (idx, next) = self.enter_quot_context(hint);
        let r = f(self);
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            q.idx = idx;
            q.next = next;
        });
        r
    }

    /// The scopes `elabTermAux` takes for `stx`: its own, and its builtin macro's try.
    pub(super) fn elab_term_scopes(&mut self, stx: &crate::syntax::Syntax) {
        let kind = stx.kind();
        self.fresh_macro_scope();
        let names = &mut self.m.st().names;
        let macro_kind = MACRO_KINDS.with(|m| {
            m.borrow_mut().get_or_insert_with(|| BUILTIN_TERM_MACROS.iter().map(|k| names.of(k)).collect()).contains(&kind)
        });
        if macro_kind {
            self.fresh_macro_scope();
        }
    }

    /// `withFreshMacroScope`'s scope.
    pub fn fresh_macro_scope(&mut self) -> u64 {
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            let k = q.next.max(FIRST_SCOPE);
            q.next = k + 1;
            k
        })
    }

    /// `withFreshMacroScope <| addMacroScope base`: `base` with a fresh scope of the current context
    /// (`Name.addMacroScope`: a name with macro scopes of the context gets one more).
    pub fn macro_scoped(&mut self, base: &str) -> Name {
        let k = self.fresh_macro_scope();
        let b = self.m.st().names.of(base);
        self.add_scope(b, k)
    }

    /// `Name.addMacroScope` of the current context: `n` with scope `k`.
    pub fn add_scope(&mut self, n: Name, k: u64) -> Name {
        let module = self.module;
        let idx = QUOT.with(|q| {
            let q = q.borrow();
            if q.module == Some(module) { q.idx } else { None }
        });
        let names = &mut self.m.st().names;
        if names.has_macro_scopes(n) {
            return names.num(n, k);
        }
        let mut m = names.str(n, "_@");
        m = names.append(m, module);
        if let Some(i) = idx {
            m = names.num(m, i as u64);
            m = names.str(m, "_hygCtx");
        }
        m = names.str(m, "_hyg");
        names.num(m, k)
    }
}
