/* The caller of the programs in Plans/Programs.lean: it hands its own arguments on, so the call is a `jmp`. */
struct answer { void *out; unsigned long status; };
__attribute__((visibility("hidden")))
struct answer entry(const void *p, unsigned long size, void *out, unsigned long room, unsigned long features);
struct answer pass(const void *p, unsigned long size, void *out, unsigned long room, unsigned long features) {
  return entry(p, size, out, room, features);
}
