//! Trusted packed-page implementation. A Pages<T> denotes one immutable
//! sequence; get(i) returns its ith value, independently of page-cache state.
//! Decoder function pointers and OnceLock initialization stay behind this API.
use crate::flat::{Data, Image};
use std::{
    collections::VecDeque,
    sync::{Arc, Mutex, OnceLock},
};

const PAGE: usize = 256;
#[derive(Default)]
struct Residents {
    bytes: usize,
    // In decode order; hits need only the OnceLock fast path.
    pages: VecDeque<(usize, usize)>,
}

pub(crate) struct Pages<T> {
    residents: Mutex<Residents>,
    decoded_bytes: fn(&[T]) -> usize,
    image: Arc<Image>,
    len: usize,
    cache: Box<[OnceLock<Box<[T]>>]>,
    decode: fn(&Image, usize) -> T,
}
impl<T> Pages<T> {
    pub(crate) fn new(
        image: Arc<Image>,
        len: usize,
        decode: fn(&Image, usize) -> T,
        decoded_bytes: fn(&[T]) -> usize,
    ) -> Self {
        Self {
            image,
            len,
            residents: Mutex::default(),
            decoded_bytes,
            cache: (0..len.div_ceil(PAGE)).map(|_| OnceLock::new()).collect(),
            decode,
        }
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
        for i in start..end {
            values.push((self.decode)(&self.image, i));
        }
        let values = values.into_boxed_slice();
        let bytes = (self.decoded_bytes)(&values);
        let mut residents = self.residents.lock().unwrap();
        residents.bytes += bytes;
        residents.pages.push_back((page, bytes));
        values
    }
    pub(crate) fn bytes(&self) -> usize {
        self.residents.lock().unwrap().bytes
    }

    pub(crate) fn trim(&mut self, limit: usize) {
        let residents = self.residents.get_mut().unwrap();
        while residents.bytes > limit {
            let (page, bytes) = residents.pages.pop_front().unwrap();
            self.cache[page].take();
            residents.bytes -= bytes;
        }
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
