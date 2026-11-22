//! Lean.Elab.Tactic.Basic's ordered macro and tactic handler search.
use super::*;
use crate::elab::syntax_cmds::native_macro::NativeMacro;
use crate::meta::Ex;
use std::rc::Rc;

enum Handler {
    Module(Rc<NativeMacro>),
    Macro(u32, bool),
    Tactic(u32, bool),
}

struct TacticFailure<S> {
    exception: Ex,
    branch: crate::elab::app::ElabBranch<S>,
    goals: Goals,
    lctx: crate::meta::Ctx,
    trees: Vec<crate::elab::info_tree::Tree>,
    holes: crate::elab::info_tree::InfoAssignment,
}

impl<C: Core> Meta<C> {
    fn no_fallback(&mut self, decl: Name) -> R<bool> {
        let rt = &mut self.rt;
        let module = rt.host.elab().module;
        let env = env::environment(rt, module).map_err(|Trap(t)| Ex::error(t))?;
        let f = rt.host.fns.no_fallback_attr;
        let attr = env::State(rt.call(f, &[]).map_err(|Trap(t)| Ex::error(t))? as O);
        let decl = syntax::lean_name(&mut rt.host, decl);
        let has_tag = rt.host.fns.has_tag;
        rt.call_borrowing(has_tag, &[attr.0 as u64, env.0 as u64, decl as u64])
            .map(|v| v != 0).map_err(|Trap(t)| Ex::error(t))
    }

    fn check_tactic_syntax_deprecation(&mut self, stx: &Stx, key: NameKey) -> R<()> {
        let rt = &mut self.rt;
        let module = rt.host.elab().module;
        let env = env::environment(rt, module).map_err(|Trap(t)| Ex::error(t))?;
        let lookup = fun(rt, "Leap.isDeprecatedSyntax");
        let deprecated = rt.call_borrowing(lookup, &[env.0 as u64, key.0 as u64])
            .map_err(|Trap(t)| Ex::error(t))?;
        if deprecated == 0 { return Ok(()); }

        let lctx = rt.host.elab().m.lctx();
        messages::run_frame(rt, stx, lctx, &[], |rt, spec| {
            let check = fun(rt, "Leap.checkTacticSyntaxDeprecation");
            rt.call_borrowing(check, &[spec as u64, bx(0) as u64])
        }).map(drop).map_err(|Trap(t)| Ex::error(t))
    }

    fn tactic_handler(&mut self, kind: &str, f: u32, core: bool, stx: &Stx, goals: &mut Goals) -> Result<Option<R<()>>, String> {
        let caller = self.rt.host.sync.suspend();
        let core_state = self.rt.host.core_state;
        if let Some(s) = core_state { frame::take_macro_scope(s); }
        let stx = syntax::to_lean(&mut self.rt.host, stx);
        let el = self.rt.host.elab();
        let (lctx, transparency) = (el.m.lctx(), el.m.transparency());
        let result = self.core_run(core, kind, |m| m.run_tactic(f, stx, goals));
        self.rt.host.sync.resume(caller);
        let el = self.rt.host.elab();
        el.m.set_transparency(transparency);
        el.m.set_lctx(lctx);
        if let Some(s) = core_state { frame::give_macro_scope(s); }
        Ok(result?.map(|out| {
            *goals = out.goals;
            out.result
        }))
    }
}

impl<C: Core> Elab<C> {
    pub(super) fn lean_meta_tactic_go(&mut self, meta: &mut Meta<C>, kind: &str, stx: &Stx, goals: &mut Goals) -> Option<R<()>> {
        let key = NameKey(syntax::lean_name(&mut meta.rt.host, stx.kind()));
        let locals = self.module_macros_for(stx.kind());
        let mut entries = Vec::new();
        let table = std::mem::take(&mut meta.rt.host.macros);
        for f in meta.applicable(Table::Macros, &table, key) {
            let name = self.m.n(&meta.rt.name_of(f));
            let h = match locals.iter().find(|m| m.decl == name) {
                Some(m) => Handler::Module(m.clone()),
                None => Handler::Macro(f, meta.is_core(&table, key, f)),
            };
            entries.push((name, h));
        }
        meta.rt.host.macros = table;
        // A freshly elaborated macro can run natively before its compiled function enters the runtime.
        let mut local_entries: Vec<_> = locals.into_iter().filter(|m| !entries.iter().any(|(n, _)| *n == m.decl))
            .map(|m| (m.decl, Handler::Module(m))).collect();
        local_entries.append(&mut entries);
        let table = std::mem::take(&mut meta.rt.host.tactics);
        for f in meta.applicable(Table::Tactics, &table, key) {
            let name = self.m.n(&meta.rt.name_of(f));
            local_entries.push((name, Handler::Tactic(f, meta.is_core(&table, key, f))));
        }
        meta.rt.host.tactics = table;
        if local_entries.is_empty() { return None; }
        Some(meta.check_tactic_syntax_deprecation(stx, key)
            .and_then(|()| self.eval_handlers(meta, kind, stx, goals, local_entries)))
    }

    fn eval_handlers(&mut self, meta: &mut Meta<C>, kind: &str, stx: &Stx, goals: &mut Goals, entries: Vec<(Name, Handler)>) -> R<()> {
        let base = self.save_elab();
        let base_goals = goals.clone();
        let base_lctx = self.m.lctx();
        let tree_start = self.info.trees.len();
        let holes = self.info.assignment.clone();
        let mut last = None;
        let mut entries = entries.into_iter().peekable();
        while let Some((decl, h)) = entries.next() {
            let result = self.run_entry(meta, kind, decl, h, stx, goals)?;
            match result {
                Some(Ok(())) => return Ok(()),
                Some(Err(ex @ (Ex::Error(_) | Ex::AbortTactic))) => {
                    if entries.peek().is_none() || meta.no_fallback(decl)? { return Err(ex); }
                    // Only the most recent real failure can be selected by throwExs.
                    last = Some(TacticFailure {
                        exception: ex,
                        branch: self.elab_branch(&base),
                        goals: goals.clone(),
                        lctx: self.m.lctx(),
                        trees: self.info.trees.split_off(tree_start),
                        holes: self.info.assignment.clone(),
                    });
                }
                Some(Err(ex)) => return Err(ex),
                None => {}
            }
            self.restore_elab(&base);
            goals.clone_from(&base_goals);
            self.m.set_lctx(base_lctx);
            self.info.trees.truncate(tree_start);
            self.info.assignment = holes.clone();
        }
        if let Some(failed) = last {
            self.goto_elab(&base, &failed.branch);
            *goals = failed.goals;
            self.m.set_lctx(failed.lctx);
            self.info.trees.extend(failed.trees);
            self.info.assignment = failed.holes;
            return Err(failed.exception);
        }
        err(format!("Unexpected syntax\n  {kind}"))
    }

    /// A declined handler leaves no failure for throwExs. Runtime faults in the bridge
    /// escape the search independently of ordinary errors from Lean handlers.
    fn run_entry(&mut self, meta: &mut Meta<C>, kind: &str, decl: Name, h: Handler, stx: &Stx, goals: &mut Goals) -> R<Option<R<()>>> {
        let expansion = match h {
            Handler::Tactic(f, core) => return meta.tactic_handler(kind, f, core, stx, goals).map_err(Ex::error),
            Handler::Module(m) => Ok(self.expand_module_macro(&m, stx)),
            Handler::Macro(f, core) => match self.native_macro(decl) {
                Some(native) => native(self, stx),
                None => {
                    let input = syntax::to_lean(&mut meta.rt.host, stx);
                    match meta.core_run(core, kind, |m| m.expand_one(f, input)) {
                        Ok(out) => Ok(out.map(|out| {
                            let s = syntax::of_lean(&mut meta.rt.host, out);
                            dec(out);
                            self.fresh_macro_scope();
                            s
                        })),
                        Err(msg) if msg.starts_with("meta layer:") => return err(msg),
                        Err(msg) => err(msg),
                    }
                }
            }
        };
        Ok(match expansion {
            Ok(Some(s)) => Some(self.with_macro_expansion_info(stx, &s, |me| me.eval_tactic(&s, goals))),
            Ok(None) => None,
            Err(e) => Some(Err(e)),
        })
    }

    /// Query the active layer of the scoped reflexivity extension, including local entries.
    pub(in crate::elab) fn matching_refl_lemmas(&mut self, rel: crate::expr::Expr) -> R<Vec<Name>> {
        let Some(meta) = Meta::<C>::get() else {
            // Standalone native elaboration gets the imported entries from its metadata.
            let mut trie = crate::meta::discr::Trie::new();
            for (i, (_, keys)) in self.m.info().refl_lemmas.iter().enumerate() {
                trie.insert(keys, i as u32);
            }
            let hits = self.m.dt_get_match(&trie, rel)?;
            return Ok(hits.into_iter().map(|i| self.m.info().refl_lemmas[i as usize].0).collect());
        };
        let rt = &mut meta.rt;
        let outer = std::mem::replace(&mut rt.host.elab, self);
        let result = messages::run_frame(rt, self.get_ref(), self.m.lctx(), &[rel], |rt, spec| {
            let f = fun(rt, "Leap.matchingReflLemmas");
            let expr = env::State(handles::expr(&mut rt.host, rel).into_raw());
            rt.call_borrowing(f, &[spec as u64, expr.0 as u64, bx(0) as u64])
        }).map(|out| unsafe {
            (0..array_size(out.0)).map(|i| syntax::native_name(&mut rt.host, array_get(out.0, i))).collect()
        });
        rt.host.elab = outer;
        result.map_err(|Trap(t)| Ex::error(t))
    }

    /// Lean's `findDeprecatedArg? env decl arg`'s new parameter: `None` when `arg` is no deprecated parameter of
    /// `decl`, `Some(None)` when it was removed. Each declaration's entries are read once per module (and again after
    /// its `[deprecated_arg]` attribute); without the meta layer no parameter is deprecated.
    pub(in crate::elab) fn deprecated_arg_of(&mut self, decl: Name, arg: Name) -> R<Option<Option<Name>>> {
        let Some(meta) = Meta::<C>::get() else { return Ok(None) };
        if let Some(entries) = meta.rt.host.deprecated_args.get(&decl) {
            return Ok(entries.iter().find(|(old, _)| *old == arg).map(|&(_, new)| new));
        }
        let rt = &mut meta.rt;
        let outer = std::mem::replace(&mut rt.host.elab, self);
        let result = messages::run_frame(rt, self.get_ref(), self.m.lctx(), &[], |rt, spec| {
            let f = fun(rt, "Leap.deprecatedArgsOf");
            let d = syntax::lean_name(&mut rt.host, decl);
            rt.call_borrowing(f, &[spec as u64, d as u64, bx(0) as u64])
        }).map(|out| unsafe {
            (0..array_size(out.0)).map(|i| {
                let pair = array_get(out.0, i);
                let new = ctor_get(pair, 1);
                let new = (!is_scalar(new)).then(|| syntax::native_name(&mut rt.host, ctor_get(new, 0)));
                (syntax::native_name(&mut rt.host, ctor_get(pair, 0)), new)
            }).collect::<Vec<_>>()
        });
        rt.host.elab = outer;
        let entries = result.map_err(|Trap(t)| Ex::error(t))?;
        let found = entries.iter().find(|(old, _)| *old == arg).map(|&(_, new)| new);
        meta.rt.host.deprecated_args.insert(decl, entries);
        Ok(found)
    }

    /// Whether Lean's unknown identifier error for `n` adds hints (`Leap.unknownIdHasHints`), for the environment as it
    /// is; without the meta layer there are none.
    pub(in crate::elab) fn unknown_id_has_hints(&mut self, n: Name) -> R<bool> {
        let Some(meta) = Meta::<C>::get() else { return Ok(false) };
        let key = (n, self.exporting(), self.m.env().len());
        if let Some(&hints) = meta.rt.host.unknown_id_hints.get(&key) {
            return Ok(hints);
        }
        let rt = &mut meta.rt;
        let outer = std::mem::replace(&mut rt.host.elab, self);
        let result = messages::run_frame(rt, self.get_ref(), self.m.lctx(), &[], |rt, spec| {
            let f = fun(rt, "Leap.unknownIdHasHints");
            let name = syntax::lean_name(&mut rt.host, n);
            rt.call_borrowing(f, &[spec as u64, name as u64, bx(0) as u64])
        }).map(|out| out.0 as usize != bx(0) as usize);
        rt.host.elab = outer;
        let hints = result.map_err(|Trap(t)| Ex::error(t))?;
        meta.rt.host.unknown_id_hints.insert(key, hints);
        Ok(hints)
    }

    /// Attributes Lean code applies can add suggestions for unknown identifiers.
    pub(in crate::elab) fn forget_unknown_id_hints(&mut self) {
        if let Some(meta) = Meta::<C>::get() {
            meta.rt.host.unknown_id_hints.clear();
        }
    }

    /// `decl`'s `[deprecated_arg]` entries change.
    pub(in crate::elab) fn forget_deprecated_args(&mut self, decl: Name) {
        if let Some(meta) = Meta::<C>::get() {
            meta.rt.host.deprecated_args.remove(&decl);
        }
    }

    pub(in crate::elab) fn lean_builtin_tactic(&mut self, decl: &str, goals: &mut Goals) -> R<()> {
        let Some(meta) = Meta::<C>::get() else { return err(format!("{decl} needs the meta layer")) };
        let Some(f) = meta.rt.find_str(decl) else { return err(format!("meta layer: no IR for {decl}")) };
        let saved = std::mem::replace(&mut meta.rt.host.elab, self);
        let result = meta.tactic_handler(decl, f, true, &Stx::missing(), goals);
        meta.rt.host.elab = saved;
        result.map_err(Ex::error)?.unwrap_or_else(|| err(format!("unsupported syntax {decl}")))
    }
}
