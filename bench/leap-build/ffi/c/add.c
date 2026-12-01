#include <lean/lean.h>

LEAN_EXPORT uint32_t ffi_add(uint32_t a, uint32_t b) { return a + b + 1; }

lean_obj_res ffi_succ_u16(uint16_t x);
lean_obj_res ffi_pair(lean_obj_arg alpha, lean_obj_arg a, lean_obj_arg b);

LEAN_EXPORT lean_obj_res ffi_twice(uint16_t x) {
  lean_object * first = ffi_succ_u16(x);
  uint16_t y = (uint16_t)lean_unbox(lean_ctor_get(first, 0));
  return ffi_pair(lean_box(0), first, ffi_succ_u16((uint16_t)(y * 10)));
}
