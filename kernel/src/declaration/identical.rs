//! Exact source identity, without reduction or changes to checking state.
use super::*;
use crate::{
    env::Identity,
    term::{Node, Terms, Univ},
};
use rustc_hash::FxHashSet;

/// Imported compound nodes need not be hash-consed. Memoizing pairs bounds
/// comparison by the visited DAG, including when a new term uses base children.
#[derive(Default)]
struct Equal {
    exprs: FxHashSet<(Expr, Expr)>,
    levels: FxHashSet<(u32, u32)>,
}
impl Equal {
    fn level(&mut self, t: &Terms, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let mut todo = vec![(a, b)];
        while let Some((a, b)) = todo.pop() {
            if a == b || !self.levels.insert((a, b)) {
                continue;
            }
            let (Some(a), Some(b)) = (
                t.u.levels.try_get(a as usize),
                t.u.levels.try_get(b as usize),
            ) else {
                return false;
            };
            match (*a, *b) {
                (Univ::Zero, Univ::Zero) => {}
                (Univ::Param(a), Univ::Param(b)) if a == b => {}
                (Univ::Succ(a), Univ::Succ(b)) => todo.push((a, b)),
                (Univ::Max(a, b), Univ::Max(c, d)) | (Univ::IMax(a, b), Univ::IMax(c, d)) => {
                    todo.push((a, c));
                    todo.push((b, d));
                }
                _ => return false,
            }
        }
        true
    }
    fn expr(&mut self, t: &Terms, a: Expr, b: Expr) -> bool {
        if a == b {
            return true;
        }
        let mut todo = vec![(a, b)];
        while let Some((a, b)) = todo.pop() {
            if a == b || !self.exprs.insert((a, b)) {
                continue;
            }
            let (Some(a), Some(b)) = (t.nodes.try_get(a as usize), t.nodes.try_get(b as usize))
            else {
                return false;
            };
            match (a, b) {
                (Node::Bound(a), Node::Bound(b)) | (Node::Free(a), Node::Free(b)) if a == b => {}
                (Node::Sort(a), Node::Sort(b)) => {
                    if !self.level(t, *a, *b) {
                        return false;
                    }
                }
                (Node::Const(a, us), Node::Const(b, vs)) => {
                    if a != b || us.len() != vs.len() {
                        return false;
                    }
                    let mut i = 0;
                    while i < us.len() {
                        if !self.level(t, us[i], vs[i]) {
                            return false;
                        }
                        i += 1;
                    }
                }
                (Node::App(a, b), Node::App(c, d))
                | (Node::Lam(a, b), Node::Lam(c, d))
                | (Node::Pi(a, b), Node::Pi(c, d)) => {
                    todo.push((*a, *c));
                    todo.push((*b, *d));
                }
                (Node::Let(a, b, c), Node::Let(d, e, f)) => {
                    todo.push((*a, *d));
                    todo.push((*b, *e));
                    todo.push((*c, *f));
                }
                (Node::Proj(n, i, a), Node::Proj(m, j, b)) if n == m && i == j => {
                    todo.push((*a, *b))
                }
                (Node::Nat(a), Node::Nat(b)) if a == b => {}
                (Node::Str(a), Node::Str(b)) if a == b => {}
                _ => return false,
            }
        }
        true
    }
    fn signature(&mut self, input: &Input, new: &Signature, old: &Decl) -> bool {
        new.name == old.name && new.params == old.params && self.expr(&input.t, new.ty, old.ty)
    }
}

fn hints_equal(a: Hints, b: Hints) -> bool {
    match (a, b) {
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => true,
        (Hints::Regular(a), Hints::Regular(b)) => a == b,
        _ => false,
    }
}

impl Input {
    /// False denotes a fresh name. An occupied name must match every source
    /// field; partial blocks and conflicting names fail before any mutation.
    pub(super) fn identical_redeclaration(&self, new: &Declaration) -> Result<bool> {
        if let Declaration::Inductive(block) = new {
            return self.identical_block(block);
        }
        if let Declaration::MutualDefinitions { defs, safety } = new {
            return self.identical_mutual_definitions(defs, *safety);
        }
        let signature = match new {
            Declaration::Axiom { signature, .. }
            | Declaration::Definition { signature, .. }
            | Declaration::Theorem { signature, .. }
            | Declaration::Opaque { signature, .. }
            | Declaration::Quotient { signature, .. } => signature,
            Declaration::Inductive(_) | Declaration::MutualDefinitions { .. } => unreachable!(),
        };
        let Some(old) = self.env.decls.get(&signature.name) else {
            return Ok(false);
        };
        let mut eq = Equal::default();
        let same = eq.signature(self, signature, old)
            && match new {
                Declaration::Axiom { unsafe_, .. } => {
                    matches!(old.kind, Kind::Axiom)
                        && old.identity.is_none()
                        && old.unsafe_ == *unsafe_
                        && !old.partial
                }
                Declaration::Definition {
                    value,
                    hints,
                    safety,
                    ..
                } => {
                    if let Kind::Definition {
                        value: old_value,
                        hints: old_hints,
                    } = old.kind
                    {
                        old.unsafe_ == matches!(safety, Safety::Unsafe)
                            && old.partial == matches!(safety, Safety::Partial)
                            && hints_equal(*hints, old_hints)
                            && eq.expr(&self.t, *value, old_value)
                    } else {
                        false
                    }
                }
                Declaration::Theorem { value, .. } => {
                    matches!(old.kind, Kind::Opaque)
                        && !old.unsafe_
                        && !old.partial
                        && match old.identity.as_deref() {
                            Some(Identity::Body {
                                value: old_value,
                                theorem: true,
                            }) => eq.expr(&self.t, *value, *old_value),
                            _ => false,
                        }
                }
                Declaration::Opaque { value, unsafe_, .. } => {
                    matches!(old.kind, Kind::Opaque)
                        && old.unsafe_ == *unsafe_
                        && !old.partial
                        && match old.identity.as_deref() {
                            Some(Identity::Body {
                                value: old_value,
                                theorem: false,
                            }) => eq.expr(&self.t, *value, *old_value),
                            _ => false,
                        }
                }
                Declaration::Quotient { kind, .. } => {
                    !old.unsafe_
                        && !old.partial
                        && match &old.kind {
                            Kind::Quot(old_kind) => old_kind == kind.as_str(),
                            _ => false,
                        }
                }
                Declaration::Inductive(_) | Declaration::MutualDefinitions { .. } => false,
            };
        if same {
            Ok(true)
        } else {
            Err(crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: signature.name }, "conflicting duplicate declaration"))
        }
    }
    /// A block is new when none of its names is occupied, identical when every
    /// member matches an existing definition of the same safety, and an error
    /// otherwise.
    fn identical_mutual_definitions(&self, defs: &[MutualDefinition], safety: Safety) -> Result<bool> {
        let names: Vec<Name> = defs.iter().map(|d| d.signature.name).collect();
        if crate::parse::has_duplicates(&names) {
            return Err("duplicate names in mutual definition block".into());
        }
        let occupied = defs
            .iter()
            .filter(|d| self.env.decls.contains_key(&d.signature.name))
            .count();
        if occupied == 0 {
            return Ok(false);
        }
        if occupied < defs.len() {
            return Err("partially present mutual definition block".into());
        }
        for d in defs {
            self.identical_redeclaration(&Declaration::Definition {
                signature: d.signature.clone(),
                value: d.value,
                hints: d.hints,
                safety,
            })?;
        }
        Ok(true)
    }
    fn identical_block(&self, block: &InductiveBlock) -> Result<bool> {
        let mut names = Vec::new();
        let mut used = FxHashSet::default();
        let mut occupied = false;
        let mut missing = false;
        for i in &block.types {
            names.push(i.signature.name);
            if !used.insert(i.signature.name) {
                return Err("duplicate inductive block name".into());
            }
            if self.env.decls.contains_key(&i.signature.name) {
                occupied = true;
            } else {
                missing = true;
            }
            for c in &i.constructors {
                if !used.insert(c.signature.name) {
                    return Err("duplicate inductive block name".into());
                }
                if self.env.decls.contains_key(&c.signature.name) {
                    occupied = true;
                } else {
                    missing = true;
                }
            }
        }
        if !occupied {
            return Ok(false);
        }
        if missing {
            return Err("partially present inductive block".into());
        }
        let mut eq = Equal::default();
        for i in &block.types {
            self.identical_type(&mut eq, i, block.params, &names)?;
        }
        Ok(true)
    }
    #[inline]
    fn identical_type(
        &self,
        eq: &mut Equal,
        i: &Inductive,
        block_params: u32,
        names: &Vec<Name>,
    ) -> Result<()> {
        let old = &self.env.decls[&i.signature.name];
        if !eq.signature(self, &i.signature, old) || old.partial {
            return Err("conflicting duplicate inductive signature".into());
        }
        let Some(Identity::Inductive {
            params,
            indices,
            ctors,
            all,
            unsafe_,
            ..
        }) = old.identity.as_deref()
        else {
            return Err("conflicting duplicate inductive kind".into());
        };
        // Identical signatures and block structure determine the computed metadata.
        if *params != block_params as usize
            || *indices != i.indices as usize
            || all != names
            || *unsafe_ != i.unsafe_
            || ctors.len() != i.constructors.len()
        {
            return Err("conflicting duplicate inductive metadata".into());
        }
        let mut index = 0;
        while index < i.constructors.len() {
            let c = &i.constructors[index];
            if ctors[index] != c.signature.name {
                return Err("conflicting duplicate constructor order".into());
            }
            self.identical_constructor(eq, c, i.signature.name, block_params)?;
            index += 1;
        }
        Ok(())
    }
    #[inline]
    fn identical_constructor(
        &self,
        eq: &mut Equal,
        c: &Constructor,
        parent: Name,
        block_params: u32,
    ) -> Result<()> {
        let old = &self.env.decls[&c.signature.name];
        if !eq.signature(self, &c.signature, old) || old.partial {
            return Err("conflicting duplicate constructor signature".into());
        }
        let (induct, params, fields, unsafe_) = match old.identity.as_deref() {
            Some(Identity::Constructor {
                induct,
                params,
                fields,
                unsafe_,
            }) => (*induct, *params, *fields, *unsafe_),
            _ => match old.kind {
                Kind::Constructor {
                    induct,
                    params,
                    fields,
                } => (induct, params, fields, old.unsafe_),
                _ => return Err("conflicting duplicate constructor kind".into()),
            },
        };
        if induct != parent
            || params != block_params as usize
            || fields != c.fields as usize
            || unsafe_ != c.unsafe_
        {
            return Err("conflicting duplicate constructor metadata".into());
        }
        Ok(())
    }
}
