#include <lean/lean.h>
uint64_t sum_u64(const void *, uint64_t);
LEAN_EXPORT uint64_t lean_total(b_lean_obj_arg a) { return sum_u64(lean_sarray_cptr(a), lean_sarray_size(a) / 8); }
