#include <mimalloc.h>

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}
