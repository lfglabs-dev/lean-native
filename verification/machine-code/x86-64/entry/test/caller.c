/* The caller of the example in Entry/Witness.lean. */
struct answer { void *out; unsigned long status; };
__attribute__((visibility("hidden")))
struct answer filter_mod3(const void *p, unsigned long size, void *out, unsigned long room, unsigned long features);
unsigned long kept(const void *p, unsigned long size, void *out, unsigned long features) {
  struct answer a = filter_mod3(p, size, out, size + 16, features);
  return a.status;
}
