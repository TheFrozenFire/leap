#include <mimalloc.h>

extern void _mi_theap_default_set(mi_theap_t* theap);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

/* Switch a forked child's default mimalloc thread heap to a fresh heap so new
   allocations come from clean pages rather than reusing free slots inside the
   zygote's inherited partially-filled pages (which would trigger CoW). */
void leap_after_fork_allocator(void) {
    mi_heap_t* heap = mi_heap_new();
    if (heap) {
        mi_theap_t* theap = mi_heap_theap(heap);
        if (theap) {
            _mi_theap_default_set(theap);
        }
    }
}
