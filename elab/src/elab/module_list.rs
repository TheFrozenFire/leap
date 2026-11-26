use std::cell::Cell;
use std::rc::{Rc, Weak};

pub(super) type TaskEntryMark = Rc<Cell<[usize; 3]>>;

/// A list of module entries. Each running task keeps a mark separating the entries it began with from later ones.
/// Removing an entry also removes it from the prefix of every live mark that included it.
pub struct ModuleList<T> {
    entries: Vec<T>,
    marks: Vec<(Weak<Cell<[usize; 3]>>, usize)>,
}

impl<T> Default for ModuleList<T> {
    fn default() -> Self {
        Self { entries: Vec::new(), marks: Vec::new() }
    }
}

impl<T> std::ops::Deref for ModuleList<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.entries
    }
}

impl<T> ModuleList<T> {
    pub(super) fn track(&mut self, mark: &TaskEntryMark, index: usize) {
        self.marks.retain(|(mark, _)| mark.strong_count() != 0);
        self.marks.push((Rc::downgrade(mark), index));
    }

    pub fn push(&mut self, entry: T) {
        self.entries.push(entry);
    }

    pub fn extend(&mut self, entries: impl IntoIterator<Item = T>) {
        self.entries.extend(entries);
    }

    pub fn clear(&mut self) {
        self.truncate(0);
    }

    pub(super) fn truncate(&mut self, len: usize) {
        self.entries.truncate(len);
        Self::update_marks(&mut self.marks, |mark| mark.min(len));
    }

    pub(crate) fn take(&mut self) -> Vec<T> {
        Self::update_marks(&mut self.marks, |_| 0);
        std::mem::take(&mut self.entries)
    }

    pub(super) fn drain_from(&mut self, start: usize) -> std::vec::Drain<'_, T> {
        let drain = self.entries.drain(start..);
        Self::update_marks(&mut self.marks, |mark| mark.min(start));
        drain
    }

    pub(super) fn extract_from(&mut self, start: usize, mut remove: impl FnMut(&T) -> bool) -> impl Iterator<Item = T> {
        let mut position = start;
        let marks = &mut self.marks;
        self.entries.extract_if(start.., move |entry| {
            if remove(entry) {
                Self::update_marks(marks, |mark| mark - usize::from(mark > position));
                true
            } else {
                position += 1;
                false
            }
        })
    }

    fn update_marks(marks: &mut Vec<(Weak<Cell<[usize; 3]>>, usize)>, update: impl Fn(usize) -> usize) {
        marks.retain(|(mark, index)| {
            let Some(mark) = mark.upgrade() else { return false; };
            let mut positions = mark.get();
            positions[*index] = update(positions[*index]);
            mark.set(positions);
            true
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn task_marks_follow_entries_removed_while_either_task_runs() {
        let mut entries = ModuleList::default();
        entries.extend([1, 2, 3]);
        let first = Rc::new(Cell::new([entries.len(), 0, 0]));
        entries.track(&first, 0);
        entries.extend([4, 5]);
        let second = Rc::new(Cell::new([entries.len(), 0, 0]));
        entries.track(&second, 0);

        drop(first);
        entries.extract_from(3, |entry| *entry == 4).for_each(drop);
        assert_eq!(second.get()[0], 4);
        entries.truncate(2);
        assert_eq!(second.get()[0], 2);
        entries.push(6);
        assert_eq!(&entries[second.get()[0]..], &[6]);
    }
}
