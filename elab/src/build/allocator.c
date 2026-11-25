#include <mimalloc.h>

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

/* In a lane forked from the process that loaded the dependencies: allocate from a heap of its own, so that the lane
   fills pages of its own rather than the free space of pages it shares with the others. */
void leap_lane_heap(void) {
    mi_theap_set_default(mi_heap_theap(mi_heap_new()));
}
