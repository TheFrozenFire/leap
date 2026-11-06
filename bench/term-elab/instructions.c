// User-mode instructions retired by the calling thread, for `Leap.instructions` in TermElab.lean.
// Load with `lean --load-dynlib=libinstructions.so`; the interpreter resolves the declaration's
// mangled symbol name. Lean 4.35 erases the world token, so a `BaseIO Nat` takes no arguments.
#include <lean/lean.h>
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <string.h>
#include <stdint.h>

static int fd = -1;

LEAN_EXPORT lean_obj_res l_Leap_instructions(void) {
  if (fd < 0) {
    struct perf_event_attr a;
    memset(&a, 0, sizeof a);
    a.size = sizeof a;
    a.type = PERF_TYPE_HARDWARE;
    a.config = PERF_COUNT_HW_INSTRUCTIONS;
    a.exclude_kernel = 1;
    a.exclude_hv = 1;
    fd = syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
  }
  uint64_t v = 0;
  if (fd < 0 || read(fd, &v, sizeof v) != sizeof v) v = 0;
  return lean_uint64_to_nat(v);
}
