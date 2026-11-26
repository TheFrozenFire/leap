//! A diagnostic bookmarks the native metavariable trail. When rollback discards the part
//! a live bookmark refers to, the bookmarks share the writes that undo removed.
use super::{Delayed, MKind, MVarDecl, Meta, Undo};
use crate::{expr::Expr, level::Level, name::Name};
use rustc_hash::FxHashMap;
use std::{cell::OnceCell, rc::{Rc, Weak}};

#[derive(Clone)]
pub(crate) struct Version(Rc<Bookmark>);

struct Bookmark {
    trail: usize,
    branch: OnceCell<Branch>,
}

struct Branch {
    ancestor: Version,
    writes: Rc<[Change]>,
    start: usize,
}

#[derive(Default)]
pub(super) struct Versions(Vec<(usize, Weak<Bookmark>)>);

impl Versions {
    pub(super) fn capture(&mut self, trail: usize) -> Version {
        while let Some((position, bookmark)) = self.0.last() {
            if let Some(bookmark) = bookmark.upgrade() {
                if *position == trail { return Version(bookmark); }
                break;
            }
            self.0.pop();
        }
        let bookmark = Rc::new(Bookmark { trail, branch: OnceCell::new() });
        self.0.push((trail, Rc::downgrade(&bookmark)));
        Version(bookmark)
    }

    pub(super) fn rollback(&mut self, trail: usize) -> Option<Rollback> {
        let mut bookmarks = Vec::new();
        while self.0.last().is_some_and(|(position, _)| *position > trail) {
            if let Some(bookmark) = self.0.pop().unwrap().1.upgrade() {
                bookmarks.push(bookmark);
            }
        }
        bookmarks.reverse();
        (!bookmarks.is_empty()).then(|| Rollback { bookmarks, sealed: Vec::new(), writes: Vec::new() })
    }
}

pub(super) struct Rollback {
    bookmarks: Vec<Rc<Bookmark>>,
    sealed: Vec<(Rc<Bookmark>, usize)>,
    writes: Vec<Change>,
}

impl Rollback {
    pub(super) fn record(&mut self, m: &Meta, undo: &Undo) {
        if self.bookmarks.last().is_some_and(|b| b.trail == m.trail.len() + 1) {
            self.sealed.push((self.bookmarks.pop().unwrap(), self.writes.len()));
        }
        if !self.sealed.is_empty() && let Some(value) = Change::after(m, undo) {
            self.writes.push(value);
        }
    }

    pub(super) fn finish(self, versions: &mut Versions, trail: usize) {
        if self.sealed.is_empty() { return; }
        let ancestor = versions.capture(trail);
        let writes: Rc<[Change]> = self.writes.into();
        for (bookmark, start) in self.sealed {
            let branch = Branch { ancestor: ancestor.clone(), writes: writes.clone(), start };
            assert!(bookmark.branch.set(branch).is_ok(), "a live version is sealed once");
        }
    }
}

impl Version {
    pub(super) fn bindings(&self, m: &Meta) -> Bindings {
        let mut cursor = self;
        let mut branches = Vec::new();
        while let Some(branch) = cursor.0.branch.get() {
            branches.push(branch);
            cursor = &branch.ancestor;
        }
        let mut bindings = Bindings::default();
        for undo in m.trail[cursor.0.trail..].iter().rev() {
            if let Some(value) = Change::before(undo) {
                bindings.apply(m, &value);
            }
        }
        for branch in branches.into_iter().rev() {
            for value in branch.writes[branch.start..].iter().rev() {
                bindings.apply(m, value);
            }
        }
        bindings
    }
}

#[derive(Clone)]
enum Change {
    Assignment(u32, Option<Expr>),
    LevelAssignment(u32, Option<Level>),
    Delayed(u32, Option<Delayed>),
    Kind(u32, MKind),
    UserName(u32, Name),
    Decl(u32, Box<MVarDecl>),
    LevelDepth(u32, u32),
}

impl Change {
    fn after(m: &Meta, undo: &Undo) -> Option<Self> {
        Some(match *undo {
            Undo::Assign(i) | Undo::SetAssignment(i, _) | Undo::Reassign(i, _) =>
                Self::Assignment(i, m.assignment(i)),
            Undo::LAssign(i, _) | Undo::LReassign(i, _) =>
                Self::LevelAssignment(i, m.lassignment(i)),
            Undo::Delayed(i, _) => Self::Delayed(i, m.dassign.get(&i).cloned()),
            Undo::Kind(i, _) => Self::Kind(i, m.mdecl(i).kind),
            Undo::UserName(i, _) => Self::UserName(i, m.mdecl(i).user_name),
            Undo::Redeclare(i, _) => Self::Decl(i, Box::new(m.mdecl(i).clone())),
            Undo::LRedeclare(i, _) => Self::LevelDepth(i, m.lmvars[i as usize].depth),
            Undo::Zeta(..) => return None,
        })
    }

    fn before(undo: &Undo) -> Option<Self> {
        Some(match undo {
            &Undo::Assign(i) => Self::Assignment(i, None),
            &Undo::SetAssignment(i, value) | &Undo::Reassign(i, value) =>
                Self::Assignment(i, Some(value)),
            &Undo::LAssign(i, value) => Self::LevelAssignment(i, value),
            &Undo::LReassign(i, value) => Self::LevelAssignment(i, Some(value)),
            Undo::Delayed(i, value) => Self::Delayed(*i, value.as_deref().cloned()),
            &Undo::Kind(i, value) => Self::Kind(i, value),
            &Undo::UserName(i, value) => Self::UserName(i, value),
            Undo::Redeclare(i, value) => Self::Decl(*i, value.clone()),
            &Undo::LRedeclare(i, value) => Self::LevelDepth(i, value),
            Undo::Zeta(..) => return None,
        })
    }
}

#[derive(Default)]
pub(super) struct Bindings {
    pub(super) decls: FxHashMap<u32, MVarDecl>,
    pub(super) assignments: FxHashMap<u32, Option<Expr>>,
    pub(super) delayed: FxHashMap<u32, Option<Delayed>>,
    pub(super) level_assignments: FxHashMap<u32, Option<Level>>,
    pub(super) level_depths: FxHashMap<u32, u32>,
}

impl Bindings {
    fn apply(&mut self, m: &Meta, change: &Change) {
        match *change {
            Change::Assignment(i, value) => { self.assignments.insert(i, value); }
            Change::LevelAssignment(i, value) => { self.level_assignments.insert(i, value); }
            Change::Delayed(i, ref value) => { self.delayed.insert(i, value.clone()); }
            Change::Kind(i, kind) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).kind = kind,
            Change::UserName(i, name) => self.decls.entry(i).or_insert_with(|| m.mdecl(i).clone()).user_name = name,
            Change::Decl(i, ref decl) => { self.decls.insert(i, (**decl).clone()); }
            Change::LevelDepth(i, depth) => { self.level_depths.insert(i, depth); }
        }
    }
}
