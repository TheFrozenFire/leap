//! Trusted packed-page implementation. A Pages<T> denotes one immutable
//! sequence; get(i) returns its ith value, independently of page-cache state.
//! Decoder function pointers and OnceLock initialization stay behind this API.
use crate::flat::{Data, Image};
use std::sync::{Arc, OnceLock};

const PAGE: usize = 256;
pub(crate) struct Pages<T> {
    image: Arc<Image>,
    len: usize,
    cache: Box<[OnceLock<Box<[T]>>]>,
    decode: fn(&Image, usize) -> T,
}
impl<T> Pages<T> {
    pub(crate) fn new(image: Arc<Image>, len: usize, decode: fn(&Image, usize) -> T) -> Self {
        Self { image, len, cache: (0..len.div_ceil(PAGE)).map(|_| OnceLock::new()).collect(), decode }
    }
    #[inline]
    pub(crate) fn get(&self, i: usize) -> &T {
        let page = i / PAGE;
        let values = self.cache[page].get_or_init(|| self.decode_page(page));
        &values[i % PAGE]
    }
    fn decode_page(&self, page: usize) -> Box<[T]> {
        let start = page * PAGE;
        let end = (start + PAGE).min(self.len);
        let mut values = Vec::with_capacity(end - start);
        for i in start..end { values.push((self.decode)(&self.image, i)); }
        values.into_boxed_slice()
    }
    #[cfg(test)]
    pub(crate) fn decoded_pages(&self) -> usize {
        self.cache.iter().filter(|p| p.get().is_some()).count()
    }
}

/// A hash index sharing the immutable image backing.
pub(crate) struct HashSlots(Data);

impl HashSlots {
    pub(crate) fn new(image: &Image, section: usize) -> Self {
        Self(image.section(section))
    }

    pub(super) fn as_slice(&self) -> &[u64] {
        bytemuck::cast_slice(self.0.bytes())
    }
}
