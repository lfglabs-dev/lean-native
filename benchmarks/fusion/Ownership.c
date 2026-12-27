/* Single-threaded stock Lean runtime observations, not a proof or a shim test. */
#include <lean/lean.h>
/* leanc's bundled headers don't include stdio.h. */
extern int puts(const char *);
void lean_initialize_runtime_module(void);
#define CHECK(x) do { if (!(x)) { puts("check failed: " #x); __builtin_trap(); } } while (0)

static void check_list(lean_object *xs, lean_object *a, lean_object *b) {
    CHECK(!lean_is_scalar(xs) && lean_obj_tag(xs) == 1);
    CHECK(lean_ctor_get(xs, 0) == a);
    xs = lean_ctor_get(xs, 1);
    CHECK(!lean_is_scalar(xs) && lean_obj_tag(xs) == 1);
    CHECK(lean_ctor_get(xs, 0) == b);
    CHECK(lean_ctor_get(xs, 1) == lean_box(0));
}

static void array_case(size_t capacity, int share_push, int share_convert, int list_first) {
    /* Keep independent references to the two heap elements throughout. */
    lean_object *a = lean_mk_string("first");
    lean_object *b = lean_mk_string("second");
    CHECK(lean_is_exclusive(a) && lean_is_exclusive(b));
    lean_object *xs = lean_mk_empty_array_with_capacity(lean_box(capacity));
    CHECK(lean_array_size(xs) == 0 && lean_array_capacity(xs) >= capacity);
    lean_inc(a);
    xs = lean_array_push(xs, a);
    lean_object *old = NULL;
    if (share_push) { old = xs; lean_inc(old); }
    CHECK(lean_is_exclusive(xs) == !share_push);
    lean_inc(b);
    xs = lean_array_push(xs, b);
    if (old) {
        CHECK(old != xs && lean_array_size(old) == 1 && lean_array_get_core(old, 0) == a);
        lean_dec(old);
    }
    CHECK(lean_array_size(xs) == 2 && lean_array_get_core(xs, 0) == a && lean_array_get_core(xs, 1) == b);
    CHECK(!lean_is_exclusive(a) && !lean_is_exclusive(b));
    if (share_convert) lean_inc(xs);
    CHECK(lean_is_exclusive(xs) == !share_convert);
    lean_object *ys = lean_array_to_list(xs);
    check_list(ys, a, b);
    CHECK(!lean_is_exclusive(a) && !lean_is_exclusive(b));
    if (list_first) lean_dec(ys);
    if (share_convert) {
        CHECK(lean_array_size(xs) == 2 && lean_array_get_core(xs, 0) == a && lean_array_get_core(xs, 1) == b);
        CHECK(!lean_is_exclusive(a) && !lean_is_exclusive(b));
        lean_dec(xs);
    }
    if (!list_first) {
        check_list(ys, a, b);
        CHECK(!lean_is_exclusive(a) && !lean_is_exclusive(b));
        lean_dec(ys);
    }
    CHECK(lean_is_exclusive(a) && lean_is_exclusive(b));
    lean_dec(a);
    lean_dec(b);
}

/* One pointer occurs twice. Keep the second element live after dropping the first. */
static void duplicate_case(void) {
    lean_object *a = lean_mk_string("twice");
    lean_object *xs = lean_mk_empty_array_with_capacity(lean_box(2));
    lean_inc(a);
    xs = lean_array_push(xs, a);
    lean_inc(a);
    xs = lean_array_push(xs, a);
    lean_object *ys = lean_array_to_list(xs);
    check_list(ys, a, a);
    lean_object *tail = lean_ctor_get(ys, 1);
    lean_inc(tail);
    lean_dec(ys);
    CHECK(lean_ctor_get(tail, 0) == a && !lean_is_exclusive(a));
    lean_dec(tail);
    CHECK(lean_is_exclusive(a));
    lean_dec(a);
}

static void multiply(const char *left, const char *right, const char *product) {
    lean_object *x = lean_cstr_to_nat(left), *y = lean_cstr_to_nat(right);
    lean_object *expected = lean_cstr_to_nat(product);
    lean_object *z = lean_nat_mul(x, y);
    CHECK(lean_nat_dec_eq(z, expected));
    lean_dec(z);
    lean_dec(expected);
    /* Borrowed arguments must still be readable after releasing the result. */
    lean_object *x2 = lean_cstr_to_nat(left), *y2 = lean_cstr_to_nat(right);
    CHECK(lean_nat_dec_eq(x, x2) && lean_nat_dec_eq(y, y2));
    lean_dec(x2); lean_dec(y2); lean_dec(x); lean_dec(y);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_io_mark_end_initialization();
    CHECK(lean_array_to_list(lean_mk_empty_array_with_capacity(lean_box(0))) == lean_box(0));
    for (size_t cap = 0; cap <= 2; ++cap)
        for (int flags = 0; flags < 6; ++flags)
            array_case(cap, flags & 1, flags >= 2, flags >= 4);
    duplicate_case();
    multiply("6", "7", "42");
    multiply("4294967296", "4294967296", "18446744073709551616");
    multiply("18446744073709551616", "0", "0");
    multiply("18446744073709551616", "18446744073709551616", "340282366920938463463374607431768211456");
    puts("stock runtime: 18 array cases, duplicate and empty conversions, 4 products passed");
    return 0;
}
