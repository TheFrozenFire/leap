//! Allocation payloads of the records produced by the trusted base decoders.
use super::*;
use std::mem::{size_of, size_of_val};

/// Estimated allocation payload beyond the inline record. Charge referenced
/// data even when another owner can keep an Arc alive after eviction.
pub(super) trait Footprint {
    fn indirect_bytes(&self) -> usize {
        0
    }
}

pub(super) fn decoded_bytes<T: Footprint>(page: &[T]) -> usize {
    size_of_val(page) + page.iter().map(T::indirect_bytes).sum::<usize>()
}

const ARC_HEADER: usize = 2 * size_of::<usize>();

impl Footprint for Meta {}
impl Footprint for Univ {}

impl Footprint for Node {
    fn indirect_bytes(&self) -> usize {
        match self {
            Node::Const(_, us) if !us.is_empty() => {
                ARC_HEADER + size_of::<Vec<u32>>() + size_of_val(us.as_slice())
            }
            Node::Nat(n) => ARC_HEADER + size_of::<BigUint>() + n.bits().div_ceil(8) as usize,
            Node::Str(s) => ARC_HEADER + size_of::<String>() + s.capacity(),
            _ => 0,
        }
    }
}

impl Footprint for Arc<str> {
    fn indirect_bytes(&self) -> usize {
        ARC_HEADER + self.len()
    }
}

impl Footprint for NameKey {
    fn indirect_bytes(&self) -> usize {
        match self {
            NameKey::Str(_, s) => s.indirect_bytes(),
            NameKey::Num(_, n) => n.bits().div_ceil(8) as usize,
            NameKey::Root => 0,
        }
    }
}

impl<T: Footprint> Footprint for (T, u32) {
    fn indirect_bytes(&self) -> usize {
        self.0.indirect_bytes()
    }
}

impl Footprint for (u64, HintBucket) {
    fn indirect_bytes(&self) -> usize {
        let mut bytes = 0;
        let mut next = self.1.rest.as_deref();
        while let Some(bucket) = next {
            bytes += ARC_HEADER + size_of::<HintBucket>();
            next = bucket.rest.as_deref();
        }
        bytes
    }
}

impl Footprint for (u32, Arc<Decl>) {
    fn indirect_bytes(&self) -> usize {
        let d = &self.1;
        let mut bytes = ARC_HEADER + size_of::<Decl>() + size_of_val(d.params.as_slice());
        bytes += match &d.kind {
            Kind::Inductive { ctors, all, .. } => {
                size_of_val(ctors.as_slice()) + size_of_val(all.as_slice())
            }
            Kind::Recursor { rules, .. } => size_of_val(rules.as_slice()),
            Kind::Quot(s) => s.capacity(),
            _ => 0,
        };
        if let Some(identity) = &d.identity {
            bytes += ARC_HEADER + size_of::<Identity>();
            if let Identity::Inductive { ctors, all, .. } = &**identity {
                bytes += size_of_val(ctors.as_slice()) + size_of_val(all.as_slice());
            }
        }
        bytes
    }
}
