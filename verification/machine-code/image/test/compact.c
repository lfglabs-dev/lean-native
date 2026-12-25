/* TEST DATA, NOT PROVED: there is no proved x86-64 compaction yet. Same contract as `compact_u32` of
   arm64/lower: whole words above the limit, zeros, the number of kept words as a u64 at the end. */
typedef unsigned long u64;
void *compact_u32(const unsigned *p, u64 size, unsigned limit, unsigned *out, u64 room) {
  u64 n = size / 4, k = 0;
  for (u64 i = 0; i < n; i++) if (p[i] > limit) out[k++] = p[i];
  for (u64 i = k; i < n; i++) out[i] = 0;
  __builtin_memcpy(out + n, &k, 8);
  return out;
}
