//! Membership in immutable object images, with the last image and unmapped gap cached independently.

#[derive(Default)]
pub(super) struct ImageRanges {
    generation: usize,
    exports: Vec<(usize, usize)>,
    ranges: Vec<(usize, usize)>,
    hit: (usize, usize),
    miss: (usize, usize),
}

impl ImageRanges {
    pub(super) fn update(&mut self, images: &lean_rt::images::Images) {
        if self.generation == images.generation { return; }
        self.reset(images.modules.iter().flat_map(|module| {
            std::iter::once(module.ir).chain(module.ir_sig).chain(module.olean.into_iter().flatten())
        }).map(|r| (r.begin, r.begin + r.size)));
        self.generation = images.generation;
    }

    /// A build module's published entry region contains only immutable serialized data.
    pub(super) fn insert_export(&mut self, begin: usize, size: usize) {
        let range = (begin, begin + size);
        self.exports.push(range);
        let pos = self.ranges.partition_point(|r| r.0 < begin);
        self.ranges.insert(pos, range);
        self.miss = (0, 0);
    }

    fn reset(&mut self, ranges: impl Iterator<Item = (usize, usize)>) {
        self.ranges.clear();
        self.ranges.extend(ranges);
        self.ranges.extend_from_slice(&self.exports);
        self.ranges.sort_unstable();
        self.ranges.dedup();
        self.hit = (0, 0);
        self.miss = (0, 0);
    }

    pub(super) fn contains(&mut self, address: usize) -> bool {
        if self.miss.0 <= address && address < self.miss.1 { return false; }
        if self.hit.0 <= address && address < self.hit.1 { return true; }
        let i = self.ranges.partition_point(|r| r.0 <= address);
        if i > 0 && address < self.ranges[i - 1].1 {
            self.hit = self.ranges[i - 1];
            true
        } else {
            self.miss = (if i == 0 { 0 } else { self.ranges[i - 1].1 },
                self.ranges.get(i).map_or(usize::MAX, |r| r.0));
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn published_module_entries_invalidate_cached_gaps_and_survive_image_loads() {
        let mut images = ImageRanges::default();
        images.reset([(100, 200)].into_iter());
        assert!(!images.contains(50));
        images.insert_export(48, 8);
        assert!(images.contains(50));
        images.reset([(120, 200)].into_iter());
        assert!(images.contains(55));
        assert!(!images.contains(56));
    }

    #[test]
    fn cached_images_and_gaps_match_membership_across_image_changes() {
        let mut images = ImageRanges::default();
        assert!(!images.contains(42));
        for ranges in [vec![(10, 20), (30, 50), (60, 65)], vec![(0, 15), (40, 60)], vec![]] {
            images.reset(ranges.iter().rev().copied());
            for offset in 0..73 {
                for i in 0..73 {
                    let address = (offset + i * 17) % 73;
                    assert_eq!(images.contains(address), ranges.iter().any(|&(lo, hi)| lo <= address && address < hi));
                }
            }
        }
    }
}
