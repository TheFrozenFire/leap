//! Name resolution (Lean's `ResolveName.lean` and `resolveName`).
use crate::core::Core;
use super::{Elab, OpenDecl};
use crate::expr::Expr;
use crate::level::Level;
use crate::meta::{R, err};
use crate::name::{Name, Part};
use crate::syntax::Pre;

impl<C: Core> Elab<C> {
    /// Lean's `containsDeclOrReserved`: a constant, or a reserved name its action can realize.
    pub fn exists(&mut self, n: Name) -> bool {
        self.m.find(n).is_some() || self.reserved_name(n).is_some()
    }
    fn is_protected(&self, n: Name) -> bool {
        self.m.info().protected.contains(&n)
    }

    /// Lean's `checkPrivateInPublic` after resolving a private name in an exporting scope.
    fn warn_private_in_public(&mut self, name: Name) -> R<()> {
        if self.scope_option("backward.privateInPublic.warn").as_deref() != Some("false") {
            self.with_exporting(false, |elab| {
                let message = elab.message_with_const("Private declaration `", name,
                    "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning.");
                elab.log_at(&elab.get_ref().clone(), super::log::Severity::Warning, message)
            })?;
        }
        Ok(())
    }

    /// Lean's `isInaccessiblePrivateName`. Exporting code may admit private names under
    /// `backward.privateInPublic`; imported private names also require an effective `import all`.
    pub(super) fn is_inaccessible_private(&mut self, name: Name) -> R<bool> {
        if !self.m.st_ref().names.is_private(name) { return Ok(false); }
        // Lean's Environment.setExporting ignores the flag in a legacy file.
        if self.module_file && self.exporting() {
            if !self.m.opts().private_in_public { return Ok(true); }
            self.warn_private_in_public(name)?;
        }
        Ok(self.m.module_of(name).is_some_and(|module|
            !self.module_file || !self.m.import_all_modules().contains(&module)))
    }

    /// A private name in the current module, then the effective `import all` modules (Lean's `resolvePrivateName`).
    fn private_name(&mut self, n: Name) -> Option<Name> {
        if self.module_file && self.exporting() && !self.m.opts().private_in_public {
            return None;
        }
        let p = self.m.k().private_prefix;
        let p = self.m.st().names.append(p, self.module);
        let p = self.m.st().names.num(p, 0);
        let r = self.m.st().names.append(p, n);
        if self.exists(r) {
            return Some(r);
        }
        if self.module_file {
            for i in 0..self.m.import_all_modules().len() {
                let module = self.m.import_all_modules()[i];
                let p = self.m.k().private_prefix;
                let p = self.m.st().names.append(p, module);
                let p = self.m.st().names.num(p, 0);
                let r = self.m.st().names.append(p, n);
                if self.exists(r) {
                    return Some(r);
                }
            }
        }
        None
    }
    fn aliases(&self, n: Name, skip_protected: bool) -> Vec<Name> {
        match self.m.info().aliases.get(&n) {
            Some(ts) => ts.iter().copied().filter(|&t| !(skip_protected && self.is_protected(t)) && self.m.find(t).is_some()).collect(),
            None => Vec::new(),
        }
    }
    fn is_atomic(&self, n: Name) -> bool {
        self.m.st_ref().names.prefix(n).is_anon()
    }
    fn resolve_qualified(&mut self, ns: Name, id: Name) -> Vec<Name> {
        let r = self.m.st().names.append(ns, id);
        let atomic = self.is_atomic(id);
        let mut out = self.aliases(r, atomic);
        if !atomic || !self.is_protected(r) {
            if self.exists(r) {
                out.insert(0, r);
            } else if let Some(p) = self.private_name(r) {
                out.insert(0, p);
            }
        }
        out
    }
    fn resolve_using_namespace(&mut self, id: Name, mut ns: Name) -> Vec<Name> {
        while !ns.is_anon() {
            let r = self.resolve_qualified(ns, id);
            if !r.is_empty() {
                return r;
            }
            ns = self.m.st().names.prefix(ns);
        }
        Vec::new()
    }
    fn resolve_exact(&mut self, id: Name) -> Option<Name> {
        if self.is_atomic(id) {
            return None;
        }
        let root = self.m.k().root_prefix;
        let r = self.m.st().names.strip_prefix(root, id).unwrap_or(id);
        if self.exists(r) {
            return Some(r);
        }
        self.private_name(r)
    }
    fn resolve_open_decls(&mut self, id: Name, mut acc: Vec<Name>) -> Vec<Name> {
        // Lean's `openDecls`, most recent first.
        let opens = self.scope.opens.clone();
        for o in opens.iter().rev() {
            match o {
                OpenDecl::Simple(ns, exs) => {
                    if exs.contains(&id) {
                        continue;
                    }
                    let mut r = self.resolve_qualified(*ns, id);
                    r.append(&mut acc);
                    acc = r;
                }
                OpenDecl::Explicit(opened, resolved) => {
                    if *opened == id {
                        acc.insert(0, *resolved);
                    } else if self.m.st().names.is_prefix_of(*opened, id) {
                        let rest = self.m.st().names.strip_prefix(*opened, id).unwrap();
                        let cand = self.m.st().names.append(*resolved, rest);
                        if self.exists(cand) {
                            acc.insert(0, cand);
                        }
                    }
                }
            }
        }
        acc
    }

    /// `resolveGlobalName`: candidate constants with trailing field names.
    pub fn resolve_global(&mut self, id: Name) -> Vec<(Name, Vec<Name>)> {
        let ns = self.scope.ns;
        self.resolve_global_in(ns, id)
    }

    /// Lean's effectful `resolveGlobalName`: warn about the first private candidate in an exporting scope.
    pub(super) fn resolve_global_logged(&mut self, ns: Name, id: Name) -> R<Vec<(Name, Vec<Name>)>> {
        let candidates = self.resolve_global_in(ns, id);
        if self.module_file && self.exporting()
            && let Some((name, _)) = candidates.iter().find(|(name, _)| self.m.st_ref().names.is_private(*name))
        {
            self.warn_private_in_public(*name)?;
        }
        Ok(candidates)
    }

    pub fn resolve_global_in(&mut self, ns: Name, id: Name) -> Vec<(Name, Vec<Name>)> {
        let (base, scopes) = self.split_macro_scopes(id);
        let mut projs: Vec<Name> = Vec::new();
        let mut cur = base;
        loop {
            let Part::Str(s) = self.m.st().names.part(cur) else { return Vec::new() };
            if cur.is_anon() {
                return Vec::new();
            }
            let idv = self.review(cur, scopes);
            let r = self.resolve_using_namespace(idv, ns);
            if !r.is_empty() {
                return dedup(r).into_iter().map(|n| (n, projs.clone())).collect();
            }
            if let Some(n) = self.resolve_exact(idv) {
                return vec![(n, projs)];
            }
            let mut r = Vec::new();
            if self.exists(idv) {
                r.push(idv);
            }
            if let Some(p) = self.private_name(idv) {
                r.insert(0, p);
            }
            let mut r = self.resolve_open_decls(idv, r);
            let atomic = self.is_atomic(idv);
            let mut al = self.aliases(idv, atomic);
            al.append(&mut r);
            if !al.is_empty() {
                return dedup(al).into_iter().map(|n| (n, projs.clone())).collect();
            }
            let field = self.m.st().names.mk(Name::ANON, Part::Str(s));
            projs.insert(0, field);
            cur = self.m.st().names.prefix(cur);
            if cur.is_anon() {
                return Vec::new();
            }
        }
    }

    /// Lean's `unresolveNameGlobal?`: the shortest name that resolves to `n0` alone (`resolveGlobalName`) and satisfies
    /// `filter`, taken from the suffixes of `n0`'s aliases (only those exported into a parent namespace of `n0` unless
    /// `allow_horiz_aliases`) and then of `_root_.n0`, with `n0`'s macro scopes; with `full_names`, `n0` itself or
    /// `_root_.n0`. `None` when no name refers to `n0` (a private name of another module).
    pub fn unresolve_name_global(&mut self, n0: Name, full_names: bool, allow_horiz_aliases: bool, filter: &mut dyn FnMut(&mut Self, Name) -> bool) -> Option<Name> {
        let (base, scopes) = self.split_macro_scopes(n0);
        let n1 = self.private_to_user(base);
        let root = self.m.n("_root_");
        let rooted = self.m.st().names.append(root, n1);
        if full_names {
            return self.try_unresolve(n0, scopes, n1, filter).or_else(|| self.try_unresolve(n0, scopes, rooted, filter));
        }
        // `getRevAliases`: the aliases that stand for `n0`.
        let mut aliases: Vec<Name> = self.m.info().aliases.iter().filter(|(_, ts)| ts.contains(&n0)).map(|(&a, _)| a).collect();
        if !allow_horiz_aliases {
            let n1_prefix = self.m.st_ref().names.prefix(n1);
            aliases.retain(|&a| {
                let p = self.m.st_ref().names.prefix(a);
                self.m.st_ref().names.is_prefix_of(p, n1_prefix)
            });
        }
        for a in aliases {
            if let Some(r) = self.unresolve_core(n0, None, a, filter) {
                return Some(r);
            }
        }
        self.unresolve_core(n0, scopes, rooted, filter)
    }

    /// `unresolveNameGlobal?.unresolveNameCore`: the suffixes of `n` (its private prefix dropped), shortest first.
    fn unresolve_core(&mut self, n0: Name, scopes: Option<Name>, n: Name, filter: &mut dyn FnMut(&mut Self, Name) -> bool) -> Option<Name> {
        if self.m.st_ref().names.has_macro_scopes(n) {
            return None;
        }
        let n = self.private_to_user(n);
        let parts = self.m.st_ref().names.parts(n);
        for i in (0..parts.len()).rev() {
            let mut cand = Name::ANON;
            for &p in &parts[i..] {
                cand = self.m.st().names.mk(cand, p);
            }
            if let Some(r) = self.try_unresolve(n0, scopes, cand, filter) {
                return Some(r);
            }
        }
        None
    }

    /// `unresolveNameGlobal?.tryResolve`: `n` with the macro scopes, when it resolves to `n0` alone and passes `filter`.
    fn try_unresolve(&mut self, n0: Name, scopes: Option<Name>, n: Name, filter: &mut dyn FnMut(&mut Self, Name) -> bool) -> Option<Name> {
        let n = self.review(n, scopes);
        let r = self.resolve_global(n);
        (r.len() == 1 && r[0].0 == n0 && filter(self, n)).then_some(n)
    }

    /// Lean's `unresolveNameGlobalAvoidingLocals`: `unresolve_name_global` of a name no local variable takes, else `n0`.
    pub fn unresolve_name_global_avoiding_locals(&mut self, n0: Name) -> Name {
        self.unresolve_name_global(n0, false, false, &mut |me, n| me.resolve_local(n).is_none()).unwrap_or(n0)
    }

        /// A name without its macro scopes, and the macro-scope suffix (from `_@`).
    pub fn split_macro_scopes(&mut self, n: Name) -> (Name, Option<Name>) {
        if !self.m.st().names.has_macro_scopes(n) {
            return (n, None);
        }
        let base = self.m.st().names.erase_macro_scopes(n);
        let suffix = self.m.st().names.strip_prefix(base, n);
        (base, suffix)
    }
    pub fn review(&mut self, base: Name, scopes: Option<Name>) -> Name {
        match scopes {
            None => base,
            Some(s) => self.m.st().names.append(base, s),
        }
    }

    /// Lean's `resolveLocalName`: a local variable named `n` (or a prefix of `n`, with the rest as fields). An
    /// auxiliary declaration of a recursive definition matches by its full name (`matchAuxRecDecl?`), and is
    /// skipped for a prefix with fields once a longer prefix named a global constant.
    pub fn resolve_local(&mut self, n: Name) -> Option<(Expr, Vec<Name>)> {
        let (base, scopes) = self.split_macro_scopes(n);
        let c = self.m.lctx();
        let mut projs: Vec<Name> = Vec::new();
        let mut cur = base;
        while !cur.is_anon() {
            let given = self.review(cur, scopes);
            let indexed = self.m.ctx_find_name(c, given);
            // Only a recursive declaration with the same last component can match a qualified
            // prefix. Keep the ordinary indexed lookup for all other names.
            let part = self.m.st_ref().names.part(cur);
            let could_match_aux = (0..self.aux_rec_decls.len()).any(|i| {
                let (x, full) = self.aux_rec_decls[i];
                if indexed.is_some_and(|y| self.m.st_ref().same_fvar(x, y)) { return true; }
                let full = self.m.st().names.erase_macro_scopes(full);
                !full.is_anon() && self.m.st_ref().names.part(full) == part && self.m.local_fvar(c, x).is_some()
            });
            let local = if could_match_aux {
                let mut longer = base;
                let mut skip_aux = false;
                while longer != cur {
                    let given = self.review(longer, scopes);
                    if self.resolve_global(given).iter().any(|(_, fs)| fs.is_empty()) {
                        skip_aux = true;
                        break;
                    }
                    longer = self.m.st_ref().names.prefix(longer);
                }
                let fvars = self.m.ctx_named(c);
                self.find_local_decl(&fvars, cur, scopes, skip_aux)
            } else {
                indexed
            };
            if let Some(x) = local {
                return Some((self.m.st().fvar(x), projs));
            }
            match self.m.st().names.part(cur) {
                Part::Str(s) => {
                    let field = self.m.st().names.mk(Name::ANON, Part::Str(s));
                    projs.insert(0, field);
                }
                Part::Num(_) => return None,
            }
            cur = self.m.st().names.prefix(cur);
        }
        None
    }

    /// Full name attached to an auxiliary declaration's Lean FVarId, shared by its context versions.
    /// Lean's `withAuxDecl`: `x` is the local of the declaration `full` (`LocalDeclKind.auxDecl`, its full name in
    /// `auxDeclToFullName`).
    pub(super) fn register_aux_decl(&mut self, x: u32, full: Name) {
        self.m.set_local_kind(x, crate::meta::LocalKind::AuxDecl);
        std::rc::Rc::make_mut(&mut self.aux_rec_decls).push((x, full));
    }

    pub(super) fn aux_rec_name(&self, x: u32) -> Option<Name> {
        let st = self.m.st_ref();
        let root = st.fvar_root(x);
        self.aux_rec_decls.iter().find(|&&(y, _)| st.fvar_root(y) == root).map(|&(_, name)| name)
    }

    /// `findLocalDecl?`: the latest local matching the name `base` with macro scopes `scopes`, then, unless
    /// `skip_aux`, an auxiliary declaration of exactly that name.
    fn find_local_decl(&mut self, fvars: &[(u32, Name)], base: Name, scopes: Option<Name>, skip_aux: bool) -> Option<u32> {
        let given = self.review(base, scopes);
        for &(x, name) in fvars.iter().rev() {
            match self.aux_rec_name(x) {
                Some(full) => {
                    if !skip_aux && self.match_aux_rec_decl(name, full, base, scopes) {
                        return Some(x);
                    }
                }
                None => {
                    if name == given {
                        return Some(x);
                    }
                }
            }
        }
        if skip_aux {
            return None;
        }
        fvars.iter().rev().find(|&&(x, name)| self.aux_rec_name(x).is_some() && name == given).map(|&(x, _)| x)
    }

    /// `matchAuxRecDecl?`: whether the auxiliary declaration named `local` of the definition `full` matches the given name.
    /// Under a namespace prefixing the definition's name, the local's name is a suffix of the given name and that
    /// a suffix of the definition's (as `let rec` and `where` declarations are named); otherwise the given name in
    /// the current namespace or one of its prefixes is the definition's name.
    fn match_aux_rec_decl(&mut self, local: Name, full: Name, base: Name, scopes: Option<Name>) -> bool {
        let (fbase, fscopes) = self.split_macro_scopes(full);
        let fbase = self.private_to_user(fbase);
        let full = self.review(fbase, fscopes);
        let ns = self.scope.ns;
        if self.m.st_ref().names.is_prefix_of(ns, full) {
            let (lbase, lscopes) = self.split_macro_scopes(local);
            return lscopes == scopes && self.name_is_suffix_of(lbase, base) && scopes == fscopes && self.name_is_suffix_of(base, fbase);
        }
        let mut ns = ns;
        loop {
            let qualified = self.m.st().names.append(ns, base);
            if self.review(qualified, scopes) == full {
                return true;
            }
            if ns.is_anon() || !matches!(self.m.st().names.part(ns), Part::Str(_)) {
                return false;
            }
            ns = self.m.st().names.prefix(ns);
        }
    }

    /// `Name.isSuffixOf`: whether `a`'s components end `b`'s.
    pub(super) fn name_is_suffix_of(&self, mut suffix: Name, mut name: Name) -> bool {
        let names = &self.m.st_ref().names;
        while !suffix.is_anon() {
            if name.is_anon() || names.part(suffix) != names.part(name) {
                return false;
            }
            suffix = names.prefix(suffix);
            name = names.prefix(name);
        }
        true
    }

    /// A constant with the given explicit universe levels (the rest fresh).
    /// Lean's `mkFreshLevelMVars` (behind `mkConst` and `mkConstWithFreshMVarLevels`): `n` new level
    /// metavariables, the list built by prepending, so the last parameter gets the first one. The
    /// order decides the names `levelMVarToParam` gives a declaration's universes.
    pub(super) fn fresh_levels(&mut self, n: usize) -> Vec<Level> {
        let mut us: Vec<Level> = (0..n).map(|_| self.m.new_lmvar()).collect();
        us.reverse();
        us
    }

    pub fn mk_const(&mut self, c: Name, explicit: &[Level]) -> R<Expr> {
        let Some(ci) = self.m.find(c) else { return err(format!("unknown constant {}", self.m.st().names.display(c))) };
        let n = ci.lparams.len();
        if explicit.len() > n {
            return err(format!("too many explicit universe levels for {}", self.m.st().names.display(c)));
        }
        let mut us: Vec<Level> = explicit.to_vec();
        us.extend(self.fresh_levels(n - explicit.len()));
        Ok(self.m.st().cnst(c, &us))
    }

    /// `resolveName`: the candidate heads of an identifier, with trailing fields.
    pub fn resolve_name(&mut self, n: Name, pre: &[Pre], explicit: &[Level]) -> R<Vec<(Expr, Vec<Name>)>> {
        let cands = self.resolve_name_cands(n, pre, explicit)?;
        if cands.is_empty() {
            let d = self.m.st().names.erase_macro_scopes(n);
            return err(format!("Unknown identifier `{}`", self.m.st().names.display(d)));
        }
        Ok(cands.into_iter().map(|(e, fs, _)| (e, fs)).collect())
    }

    /// The candidates of `resolve_name`, none for an unknown identifier: each head, its trailing fields, and the
    /// explicit universe levels of the last field (Lean's `resolveName`: the levels apply to the last projection,
    /// not the head, when there are fields).
    pub fn resolve_name_cands(&mut self, n: Name, pre: &[Pre], explicit: &[Level]) -> R<Vec<(Expr, Vec<Name>, Vec<Level>)>> {
        // `processLocal`.
        let process_local = |me: &mut Self, e: Expr, fs: Vec<Name>| -> R<Vec<(Expr, Vec<Name>, Vec<Level>)>> {
            if !fs.is_empty() {
                return Ok(vec![(e, fs, explicit.to_vec())]);
            }
            if !explicit.is_empty() {
                use crate::meta::msg_data::MsgData;
                return me.throw_msg(crate::md!["invalid use of explicit universe parameters, `", MsgData::Expr(e), "` is a local variable"]);
            }
            Ok(vec![(e, fs, Vec::new())])
        };
        if let Some((e, fs)) = self.resolve_local(n) {
            return process_local(self, e, fs);
        }
        let pres: Vec<(Name, Vec<Name>)> = pre
            .iter()
            .filter_map(|p| match p {
                Pre::Decl(d, fs) => Some((*d, fs.iter().map(|f| self.m.st().names.str(Name::ANON, f)).collect::<Vec<_>>())),
                _ => None,
            })
            .collect();
        // A section variable a quotation captured (its unique name preresolved), ahead of global declarations.
        if let Some((x, fs)) = pres.iter().find_map(|(d, fs)| self.section_fvars.iter().find(|(u, _)| u == d).map(|&(_, x)| (x, fs.clone()))) {
            return process_local(self, x, fs);
        }
        let cands = if pres.is_empty() {
            self.realize_global_name(n)?
        } else {
            let pres: Vec<(Name, Vec<Name>)> = pres.into_iter().filter(|(c, _)| self.exists(*c)).collect();
            for (c, _) in &pres {
                self.realize_reserved(*c)?;
            }
            pres
        };
        let mut out = Vec::new();
        for (c, fs) in cands {
            // `mkConsts`: the levels apply to the last projection, not the constant.
            let (const_levels, proj_levels) = if fs.is_empty() { (explicit, Vec::new()) } else { (&[][..], explicit.to_vec()) };
            out.push((self.mk_const(c, const_levels)?, fs, proj_levels));
        }
        // Lean's `mkConsts` creates each candidate in resolution order and prepends it to the result.
        out.reverse();
        Ok(out)
    }

    /// Lean's `realizeGlobalName`: the global candidates of `n`, a reserved name kept only when its action defines it
    /// (an equation index past the last is reserved but never defined); an action's error is logged and drops it.
    fn realize_global_name(&mut self, n: Name) -> R<Vec<(Name, Vec<Name>)>> {
        let mut out = Vec::new();
        for (c, fs) in self.resolve_global_logged(self.scope.ns, n)? {
            if !self.exists(c) {
                continue;
            }
            if self.m.find(c).is_some() {
                out.push((c, fs));
                continue;
            }
            match self.realize_reserved(c) {
                Ok(()) => {
                    if self.m.find(c).is_some() {
                        out.push((c, fs));
                    }
                }
                Err(ex @ crate::meta::Ex::Error(_)) if !ex.is_runtime() => {
                    let crate::meta::Ex::Error(m) = &ex else { unreachable!() };
                    let text = format!("Failed to realize constant {}:\n  {}", self.m.st_ref().names.display(n), m.replace('\n', "\n  "));
                    let r = self.get_ref().clone();
                    self.log_at(&r, super::log::Severity::Error, text.into())?;
                }
                Err(ex) => return Err(ex),
            }
        }
        Ok(out)
    }

    /// Lean's `resolveNamespace` of an identifier: the namespaces its quotation preresolved, else those its name
    /// refers to.
    pub fn resolve_namespace_id(&mut self, id: &crate::syntax::Syntax) -> R<Vec<Name>> {
        let pre: Vec<Name> = id.pre().iter().filter_map(|p| match p {
            Pre::Namespace(ns) => Some(*ns),
            _ => None,
        }).collect();
        if !pre.is_empty() {
            return Ok(pre);
        }
        self.resolve_namespace(id.ident_name().unwrap_or(Name::ANON))
    }

    /// The namespaces `open X` refers to.
    pub fn resolve_namespace(&mut self, x: Name) -> R<Vec<Name>> {
        let mut out = Vec::new();
        // The innermost enclosing namespace `ns` with `ns ++ x` a namespace; `_root_.y` is `y`.
        let mut ns = self.scope.ns;
        loop {
            if ns.is_anon() {
                let root = self.m.k().root_prefix;
                let y = self.m.st().names.strip_prefix(root, x).unwrap_or(x);
                if self.is_namespace(y) {
                    out.push(y);
                }
                break;
            }
            let c = self.m.st().names.append(ns, x);
            if self.is_namespace(c) {
                out.push(c);
                break;
            }
            ns = self.m.st().names.prefix(ns);
        }
        // Lean's `resolveNamespaceUsingOpenDecls`: the simple `open`s without exceptions, most recent first.
        let opens = self.scope.opens.clone();
        for o in opens.iter().rev() {
            if let OpenDecl::Simple(ns, exs) = o
                && exs.is_empty()
            {
                let c = self.m.st().names.append(*ns, x);
                if self.is_namespace(c) {
                    out.push(c);
                }
            }
        }
        if out.is_empty() {
            return err(format!("unknown namespace {}", self.m.st().names.display(x)));
        }
        Ok(out)
    }
}

fn dedup(v: Vec<Name>) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::new();
    for n in v {
        if !out.contains(&n) {
            out.push(n);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Const, Env, Kind, Store};
    use crate::meta::Meta;

    fn imported_private() -> (Elab<Meta>, Name, Name) {
        let mut st = Store::empty();
        let module = st.names.of("Importer");
        let imported = st.names.of("Imported");
        let id = st.names.of("Plan.helper");
        let prefix = st.names.of("_private.Imported");
        let prefix = st.names.num(prefix, 0);
        let private = st.names.append(prefix, id);
        let ty = st.sort(Level(0));
        let env = Env::new(vec![Const { name: private, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false }]);
        let mut m = Meta::new(st, env, Default::default());
        m.import_all_modules = vec![imported];
        let mut e = Elab::new(m);
        e.new_file(module, true);
        e.set_exporting(false);
        (e, id, private)
    }

    #[test]
    fn private_import_resolves_qualified_name() {
        let (mut e, id, private) = imported_private();
        assert_eq!(e.resolve_global(id), vec![(private, Vec::new())]);
        e.m.import_all_modules.clear();
        assert!(e.resolve_global(id).is_empty());
    }

    #[test]
    fn current_private_name_precedes_imports() {
        let (mut e, id, _) = imported_private();
        let prefix = e.m.st.names.of("_private.Importer");
        let prefix = e.m.st.names.num(prefix, 0);
        let private = e.m.st.names.append(prefix, id);
        let ty = e.m.st.sort(Level(0));
        e.m.env.push(Const { name: private, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false });
        assert_eq!(e.resolve_global(id), vec![(private, Vec::new())]);
        e.set_exporting(true);
        assert!(e.resolve_global(id).is_empty());
    }

    #[test]
    fn imported_private_name_requires_nonexporting_module_context() {
        let (mut e, id, _) = imported_private();
        e.set_exporting(true);
        assert!(e.resolve_global(id).is_empty());
        e.set_exporting(false);
        e.module_file = false;
        assert!(e.resolve_global(id).is_empty());
    }
}
