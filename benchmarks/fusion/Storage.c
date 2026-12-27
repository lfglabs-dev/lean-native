// Diagnostic link only. Observe the stock push boundary without retaining a
// reference to its consumed input. Not an allocator hook or timing benchmark.
#include <lean/lean.h>
extern int printf(const char *, ...);
void lean_initialize_runtime_module(void);
extern lean_obj_res l_thresholdHash___boxed(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res l_thresholdHash_trialFold___boxed(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res __real_lean_array_push(lean_obj_arg, lean_obj_arg);
#define CHECK(x) do { if (!(x)) __builtin_trap(); } while (0)

static size_t pushes, changed, grew, full, nonexclusive, last_capacity;
static int observe;

lean_obj_res __wrap_lean_array_push(lean_obj_arg xs, lean_obj_arg x) {
    if (!observe) return __real_lean_array_push(xs, x);
    uintptr_t before = (uintptr_t)xs;
    size_t size = lean_array_size(xs), capacity = lean_array_capacity(xs);
    CHECK(size == pushes && size <= capacity);
    nonexclusive += !lean_is_exclusive(xs);
    full += size == capacity;
    lean_object *ys = __real_lean_array_push(xs, x);
    ++pushes;
    CHECK(lean_array_size(ys) == pushes);
    last_capacity = lean_array_capacity(ys);
    CHECK(last_capacity >= pushes);
    // Pin per-event behavior on this fixture, not a general runtime contract.
    if (observe == 1) {
        CHECK(((uintptr_t)ys != before) == (size == capacity));
        CHECK((last_capacity > capacity) == (size == capacity));
    }
    changed += (uintptr_t)ys != before;
    grew += last_capacity > capacity;
    return ys;
}

static void run(size_t n, uint64_t limit, int shared, int trial) {
    uint64_t seed = 187, hash = 187;
    size_t hits = 0;
    lean_object *xs = lean_mk_empty_array_with_capacity(lean_box(n));
    for (size_t i = 0; i < n; ++i) {
        seed = seed * UINT64_C(6364136223846793005) + 1;
        uint64_t x = seed >> 16;
        xs = lean_array_push(xs, lean_box_uint64(x));
        if ((x & 255) < limit) { ++hits; hash = hash * 33 + x; }
    }
    if (shared) lean_inc(xs);
    CHECK(lean_is_exclusive(xs) == !shared);
    pushes = changed = grew = full = nonexclusive = last_capacity = 0;
    observe = 1;
    lean_object *result = (trial ? l_thresholdHash_trialFold___boxed : l_thresholdHash___boxed)(
        lean_box_uint64(limit), xs, lean_box_uint64(187));
    observe = 0;
    CHECK(lean_unbox_uint64(result) == hash);
    lean_dec(result);
    if (shared) {
        CHECK(lean_is_exclusive(xs) && lean_array_size(xs) == n);
        seed = 187;
        for (size_t i = 0; i < n; ++i) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            CHECK(lean_unbox_uint64(lean_array_get_core(xs, i)) == (seed >> 16));
        }
        lean_dec(xs);
    }
    CHECK(pushes == (trial ? 0 : hits));
    printf("%zu %zu %d %d %zu %zu %zu %zu %zu %zu %zu\n", n, (size_t)limit, shared, trial,
           hits, pushes, changed, grew, full, nonexclusive, last_capacity);
}

// Same push with spare capacity. A retained alias prevents in-place update.
static void control(int shared) {
    lean_object *xs = lean_mk_empty_array_with_capacity(lean_box(8));
    if (shared) lean_inc(xs);
    pushes = changed = grew = full = nonexclusive = last_capacity = 0;
    observe = 2;
    lean_object *ys = lean_array_push(xs, lean_box(42));
    observe = 0;
    CHECK(pushes == 1 && full == 0 && changed == (size_t)shared && nonexclusive == (size_t)shared);
    CHECK(lean_array_get_core(ys, 0) == lean_box(42));
    if (shared) {
        CHECK(lean_array_size(xs) == 0);
        lean_dec(xs);
    }
    lean_dec(ys);
}

int main(void) {
    lean_initialize_runtime_module();
    control(0);
    control(1);
    const size_t sizes[] = {0, 1, 257, 65536};
    const uint64_t limits[] = {0, 1, 16, 64, 128, 256};
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 6; ++j)
        for (int shared = 0; shared <= 1; ++shared) for (int trial = 0; trial <= 1; ++trial)
            run(sizes[i], limits[j], shared, trial);
    return 0;
}
