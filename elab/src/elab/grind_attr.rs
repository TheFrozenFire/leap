//! Lean's `grind` attributes (`grind`, `grind!`, `grind?`, `grind!?`, `lia`, …; `mkGrindAttr`) in a file build. The
//! kinds that need no E-matching pattern are native: `cases`, `ext`, `funCC`, `inj` of a constant, `symbol`, and
//! `norm` and `unfold` (grind's normalizer, a simp set). Their entries are the elaboration-data records stock writes
//! (`TermElab.lean meta`'s `emitGrindEntries`). The pattern kinds (`=`, `.`, `→`, `←`, `intro`, a bare attribute and
//! the rest) and `inj` of a function of several symbols run Lean's own attribute code on the meta layer, which gives
//! the records.
use super::Elab;
use super::instances::AttrKind;
use crate::core::Core;
use crate::env::Kind;
use crate::expr::{E, Expr};
use crate::meta::{Ex, R, err};
use crate::name::Name;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// A `grind`-family attribute `inst`, written `name`, on the constant `decl` (hook in `apply_attr`).
    pub(super) fn grind_attr(&mut self, decl: Name, inst: &Syntax, name: &str) -> R<()> {
        self.m.set_hidden(&[]);
        let kind = AttrKind::of(&inst.arg(0));
        let ext = name.trim_end_matches(['!', '?']);
        let modifier = inst.arg(1).arg(1);
        let m = if modifier.nargs() > 0 { self.text(&modifier.arg(0)) } else { String::new() };
        let toks: Vec<&str> = m.split_whitespace().collect();
        let simple = matches!(toks.as_slice(), ["cases"] | ["cases", "eager"] | ["ext"] | ["funCC"] | ["inj"] | ["symbol", ..] | ["norm", ..] | ["unfold"]);
        if !simple || toks.as_slice() == ["inj"] && !self.injective_of_constant(decl) {
            let recs = self.lean_meta_grind_attribute(decl, inst, name)?;
            self.new_entries.extend(recs);
            return Ok(());
        }
        if kind == AttrKind::Local {
            return err("local grind attribute not supported yet");
        }
        let names = &self.m.st_ref().names;
        let (attr, declj) = (serde_json::json!([ext]), crate::run::name_json(names, decl));
        let scope = if kind == AttrKind::Scoped { crate::run::name_json(names, self.scope.ns) } else { serde_json::Value::Null };
        let decl_kind = self.m.find(decl).map(|c| c.kind.clone()).ok_or_else(|| Ex::Error("unknown constant".into()))?;
        let only_grind = |what: &str| if ext == "grind" { Ok(()) } else { err(format!("{what} must be set using the default `[grind]` attribute")) };
        let rec = match toks.as_slice() {
            ["cases", rest @ ..] => {
                let eager = !rest.is_empty();
                // `validateCasesAttr`: an inductive type, not recursive when eager.
                let Kind::Induct { is_rec, .. } = decl_kind else {
                    return err(format!("invalid `[grind cases]`, `{}` is not an inductive datatype or an alias for one", self.m.st_ref().names.display(decl)));
                };
                if eager && is_rec {
                    return err(format!("invalid `[grind cases eager]`, `{}` is not a non-recursive inductive datatype or an alias for one", self.m.st_ref().names.display(decl)));
                }
                serde_json::json!({ "grind": attr, "cases": declj, "eager": eager, "scope": scope })
            }
            ["ext"] => {
                // `validateExtAttr`: an `[ext]` theorem or a structure.
                let ext_thm = self.new_entries.iter().any(|r| r.get("ext") == Some(&declj)) || self.m.info().ext_theorems.iter().any(|e| e.name == decl);
                if !ext_thm && !self.m.info().structures.contains_key(&decl) {
                    return err(format!("invalid `[grind ext]`, `{}` is neither tagged with `[ext]` nor is a structure", self.m.st_ref().names.display(decl)));
                }
                serde_json::json!({ "grind": attr, "ext": declj, "scope": scope })
            }
            ["funCC"] => serde_json::json!({ "grind": attr, "funCC": declj, "scope": scope }),
            ["inj"] => {
                let f = self.injective_fn(decl)?;
                serde_json::json!({ "grind": attr, "inj": declj, "proof": declj, "symbols": [{ "const": crate::run::name_json(&self.m.st_ref().names, f) }], "levelParams": [], "scope": scope })
            }
            ["symbol", prio @ ..] => {
                only_grind("symbol priorities")?;
                // A numeral or one of `Init.Notation`'s named priorities.
                let p: u32 = match prio.join(" ").as_str() {
                    "default" => 1000,
                    "low" => 100,
                    "mid" => 500,
                    "high" => 10000,
                    s => s.parse().map_err(|_| Ex::Error("priority expected".into()))?,
                };
                serde_json::json!({ "grindSymbolPrio": declj, "prio": p, "scope": scope })
            }
            ["norm", rest @ ..] => {
                only_grind("normalizer")?;
                let post = !rest.contains(&"↓");
                let inv = rest.contains(&"←");
                let set = self.m.n("Lean.Meta.Grind.normExt");
                return self.grind_norm(set, decl, post, inv, kind);
            }
            ["unfold"] => {
                only_grind("declaration to unfold")?;
                let set = self.m.n("Lean.Meta.Grind.normExt");
                return self.grind_unfold(set, decl, kind);
            }
            _ => unreachable!("a simple kind"),
        };
        self.new_entries.push(rec);
        Ok(())
    }

    /// `mkInjectiveTheorem`'s function: `f` of the conclusion `Function.Injective f`, a constant.
    fn injective_fn(&mut self, decl: Name) -> R<Name> {
        match self.injective_conclusion(decl)? {
            Some(f) => match self.m.st_ref().get(f) {
                E::Const(n, _) => Ok(n),
                _ => err("`[grind inj]` of a function of several symbols is the meta layer's"),
            },
            None => err("invalid `[grind inj]` theorem, resulting type is not of the form `Function.Injective <fun>`"),
        }
    }

    /// Whether `decl`'s conclusion is `Function.Injective f` with `f` a constant (else the attribute is the meta
    /// layer's, which also reports a conclusion of another form).
    fn injective_of_constant(&mut self, decl: Name) -> bool {
        matches!(self.injective_conclusion(decl), Ok(Some(f)) if matches!(self.m.st_ref().get(f), E::Const(..)))
    }

    /// The `f` of `decl`'s conclusion `Function.Injective f`, eta-reduced.
    fn injective_conclusion(&mut self, decl: Name) -> R<Option<Expr>> {
        let c = self.m.find(decl).cloned().ok_or_else(|| Ex::Error("unknown constant".into()))?;
        let lctx = self.m.lctx();
        let (_, body) = self.m.forall_telescope(c.ty);
        let inj = self.m.n("Function.Injective");
        let r = if self.m.st_ref().is_app_of(body, inj, 3) {
            let f = self.m.st_ref().app_arg(body, 2);
            Some(super::instances::eta_expanded_strict(self.m.st_ref(), f).unwrap_or(f))
        } else {
            None
        };
        self.m.set_lctx(lctx);
        Ok(r)
    }
}
