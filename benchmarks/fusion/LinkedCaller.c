/* Link against the emitted CallerCases LLVM, not stock Lean caller code. */
#include <lean/lean.h>
extern int puts(const char *);
void lean_initialize_runtime_module(void);
#define CHECK(x) do { if (!(x)) { puts("check failed: " #x); __builtin_trap(); } } while (0)

extern lean_obj_res l_product(b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res l_squared(b_lean_obj_arg);
extern lean_obj_res l_reserve(b_lean_obj_arg);
extern lean_obj_res l_appendOne(lean_obj_arg, lean_obj_arg);
extern lean_obj_res l_extendView(b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res l_viewList(b_lean_obj_arg);
extern lean_obj_res l_asList(lean_obj_arg);
extern lean_obj_res l_product___boxed(lean_obj_arg, lean_obj_arg);
extern lean_obj_res l_squared___boxed(lean_obj_arg);
extern lean_obj_res l_reserve___boxed(lean_obj_arg);
extern lean_obj_res l_extendView___boxed(lean_obj_arg, lean_obj_arg);
extern lean_obj_res l_viewList___boxed(lean_obj_arg);

static void expect_nat(lean_obj_arg result, const char *decimal) {
    lean_object *expected = lean_cstr_to_nat(decimal);
    CHECK(lean_nat_dec_eq(result, expected));
    lean_dec(expected);
    lean_dec(result);
}

static void expect_list(lean_obj_arg result, b_lean_obj_arg x) {
    CHECK(!lean_is_scalar(result) && lean_obj_tag(result) == 1);
    CHECK(lean_ctor_get(result, 0) == lean_box(7));
    lean_object *tail = lean_ctor_get(result, 1);
    CHECK(!lean_is_scalar(tail) && lean_obj_tag(tail) == 1);
    CHECK(lean_ctor_get(tail, 0) == x && lean_ctor_get(tail, 1) == lean_box(0));
    CHECK(!lean_is_exclusive(x));
    lean_dec(result);
}

static void run(int boxed) {
    lean_object *x = lean_cstr_to_nat("18446744073709551616");
    CHECK(!lean_is_scalar(x) && lean_is_exclusive(x));
    if (boxed) lean_inc(x);
    expect_nat(boxed ? l_product___boxed(x, lean_box(3)) : l_product(x, lean_box(3)),
               "55340232221128654848");
    CHECK(lean_is_exclusive(x));
    if (boxed) lean_inc(x);
    expect_nat(boxed ? l_squared___boxed(x) : l_squared(x),
               "340282366920938463463374607431768211456");
    CHECK(lean_is_exclusive(x));

    lean_object *a = boxed ? l_reserve___boxed(lean_box(2)) : l_reserve(lean_box(2));
    CHECK(lean_array_size(a) == 0 && lean_array_capacity(a) >= 2);
    a = l_appendOne(a, lean_box(7));
    if (boxed) { lean_inc(a); lean_inc(x); }
    lean_object *b = boxed ? l_extendView___boxed(a, x) : l_extendView(a, x);
    CHECK(a != b && lean_is_exclusive(a) && lean_is_exclusive(b));
    CHECK(lean_array_size(a) == 1 && lean_array_get_core(a, 0) == lean_box(7));
    lean_dec(a);
    if (boxed) lean_inc(b);
    expect_list(boxed ? l_viewList___boxed(b) : l_viewList(b), x);
    CHECK(lean_is_exclusive(b) && !lean_is_exclusive(x));
    CHECK(lean_array_size(b) == 2 && lean_array_get_core(b, 1) == x);
    expect_list(l_asList(b), x);
    CHECK(lean_is_exclusive(x));
    lean_dec(x);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_io_mark_end_initialization();
    run(0);
    run(1);
    puts("linked LNIR: direct and boxed callers passed");
    return 0;
}
