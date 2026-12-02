#include <mimalloc.h>

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

void leap_lane_allocator_after_fork(void) {
    mi_heap_t *heap = mi_heap_new();
    if (heap) {
        mi_heap_set_default(heap);
    }
}
