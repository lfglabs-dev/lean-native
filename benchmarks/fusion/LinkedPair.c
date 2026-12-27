/* Different direct ownership conventions despite identical Lean function types. */
#include <lean/lean.h>
extern int puts(const char *);
void lean_initialize_runtime_module(void);
extern lean_obj_res l_total(lean_obj_arg);
extern lean_obj_res l_total_trialFold(b_lean_obj_arg);
extern lean_obj_res l_total_trialFold___boxed(lean_obj_arg);
/* Stock EmitC honors export names. Raw LNIR ingestion uses local mangling. */
#ifdef STOCK_PAIR
extern lean_obj_res fusion_before(lean_obj_arg);
extern lean_obj_res fusion_during(lean_obj_arg);
#define OWNED_BEFORE fusion_before
#define OWNED_DURING fusion_during
#else
extern lean_obj_res l_ownedBefore(lean_obj_arg);
extern lean_obj_res l_ownedDuring(lean_obj_arg);
#define OWNED_BEFORE l_ownedBefore
#define OWNED_DURING l_ownedDuring
#endif
extern lean_obj_res l_beforeTrial(lean_obj_arg);
extern lean_obj_res l_afterTrial(lean_obj_arg);
extern lean_obj_res l_duringTrial(b_lean_obj_arg);
extern lean_obj_res l_keptBefore(b_lean_obj_arg);
extern lean_obj_res l_keptDuring(b_lean_obj_arg);
extern lean_obj_res l_duringTrial___boxed(lean_obj_arg);
extern lean_obj_res l_keptBefore___boxed(lean_obj_arg);
extern lean_obj_res l_keptDuring___boxed(lean_obj_arg);
#define CHECK(x) do { if (!(x)) { puts("check failed: " #x); __builtin_trap(); } } while (0)

static lean_obj_res input(size_t n, b_lean_obj_arg big) {
    lean_object *xs = lean_box(0);
    for (size_t i = 0; i < n; ++i) {
        lean_object *node = lean_alloc_ctor(1, 2, 0);
        lean_object *x = i % 3 == 0 ? big : lean_box(i);
        lean_inc(x);
        lean_ctor_set(node, 0, x);
        lean_ctor_set(node, 1, xs);
        xs = node;
    }
    return xs;
}

static void check_result(lean_obj_arg y, b_lean_obj_arg expected) {
    CHECK(lean_nat_dec_eq(y, expected));
    lean_dec(y);
}

static void run(size_t n, const char *decimal) {
    lean_object *big = lean_cstr_to_nat("18446744073709551616");
    lean_object *expected = lean_cstr_to_nat(decimal);
    check_result(l_total(input(n, big)), expected);
    CHECK(lean_is_exclusive(big));
    check_result(l_total_trialFold___boxed(input(n, big)), expected);
    CHECK(lean_is_exclusive(big));
    check_result(OWNED_BEFORE(input(n, big)), expected);
    CHECK(lean_is_exclusive(big));
    check_result(OWNED_DURING(input(n, big)), expected);
    CHECK(lean_is_exclusive(big));
    check_result(l_beforeTrial(input(n, big)), expected);
    check_result(l_afterTrial(input(n, big)), expected);
    check_result(l_duringTrial___boxed(input(n, big)), expected);
    check_result(l_keptBefore___boxed(input(n, big)), expected);
    check_result(l_keptDuring___boxed(input(n, big)), expected);
    CHECK(lean_is_exclusive(big));
    lean_object *xs = input(n, big);
    lean_inc(xs);
    check_result(OWNED_BEFORE(xs), expected);
    lean_inc(xs);
    check_result(OWNED_DURING(xs), expected);
    check_result(l_keptBefore(xs), expected);
    check_result(l_keptDuring(xs), expected);
    check_result(l_duringTrial(xs), expected);
    lean_inc(xs);
    check_result(l_total(xs), expected);
    check_result(l_total_trialFold(xs), expected);
    lean_inc(xs);
    check_result(l_total_trialFold___boxed(xs), expected);
    for (size_t i = n; i > 0; --i) {
        CHECK(!lean_is_scalar(xs) && lean_obj_tag(xs) == 1 && lean_is_exclusive(xs));
        CHECK(lean_ctor_get(xs, 0) == ((i - 1) % 3 == 0 ? big : lean_box(i - 1)));
        lean_object *tail = lean_ctor_get(xs, 1);
        lean_inc(tail);
        lean_dec(xs);
        xs = tail;
    }
    CHECK(xs == lean_box(0) && lean_is_exclusive(big));
    lean_dec(big);
    lean_dec(expected);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_io_mark_end_initialization();
    run(0, "0");
    run(1, "18446744073709551617");
    run(4, "36893488147419103239");
    run(256, "1586419990339021460907");
#ifdef STOCK_PAIR
    puts("stock C: original and generated fold passed");
#else
    puts("linked LNIR: original and generated fold passed");
#endif
    return 0;
}
