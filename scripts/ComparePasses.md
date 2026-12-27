# The planted faults and which of them the comparison notices

Made at `4e616c81`, for each program of `benchmarks/ordinary/programs`:

    lake env lean --run scripts/ComparePasses.lean PROGRAM.lean WORKDIR --faults --args "" --args "0 1" --args "10 2" --args "300 3"

Stock Lean, passes off and passes on gave the same output, error text and exit code for all 24 programs. One wrong constant was
planted behind each stage that changes code that runs: 86 faults, **61 noticed**, 25 missed, 0 not built. Other inputs can
give other counts.

| Stage | Pass | Faults | Noticed | Missed | Not built |
|---|---|---|---|---|---|
| 1 | inline-cases | 24 | 20 | 4 | 0 |
| 2 | copy-forward | 24 | 20 | 4 | 0 |
| 4 | scalar-join-args | 5 | 4 | 1 | 0 |
| 5 | unbox-scalar-tuple | 5 | 4 | 1 | 0 |
| 6 | copy-forward | 5 | 4 | 1 | 0 |
| 7 | unbox-scalar-tuple | 5 | 3 | 2 | 0 |
| 8 | perceus-reuse | 6 | 6 | 0 | 0 |
| 11 | range-spec | 12 | 0 | 12 | 0 |

| Program | Stage | Pass | Declaration | Constant | Result |
|---|---|---|---|---|---|
| bignum_fib | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | missed |
| bignum_fib | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | missed |
| bit_count | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| bit_count | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| bit_count | 8 | perceus-reuse | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| bst_insert | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| bst_insert | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| bst_insert | 11 | range-spec | `l_Tree_find` | 0 | missed |
| calculator | 1 | inline-cases | `l_IO_println___at___00main_spec__3` | 0 | noticed: output |
| calculator | 2 | copy-forward | `l_IO_println___at___00main_spec__3` | 0 | noticed: output |
| calculator | 8 | perceus-reuse | `l_apply` | 0 | noticed: output |
| calculator | 11 | range-spec | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00makeExpr_spec__1___redArg` | 0 | missed |
| edit_distance | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | 0 | noticed: output |
| edit_distance | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | 0 | noticed: output |
| edit_distance | 11 | range-spec | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00editDistance_spec__0___redArg` | 0 | missed |
| exceptions | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| exceptions | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| exceptions | 4 | scalar-join-args | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| exceptions | 5 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| exceptions | 6 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| exceptions | 7 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| graph_bfs | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| graph_bfs | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| hashmap_churn | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| hashmap_churn | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| hashmap_churn | 11 | range-spec | `l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00churn_spec__0_spec__1_spec__2___redArg` | 0 | missed |
| json_parse | 1 | inline-cases | `l_parseValue` | 0 | missed |
| json_parse | 2 | copy-forward | `l_parseValue` | 0 | missed |
| json_parse | 4 | scalar-join-args | `l_parseObj` | 0 | missed |
| json_parse | 5 | unbox-scalar-tuple | `l_parseObj` | 0 | missed |
| json_parse | 6 | copy-forward | `l_parseObj` | 0 | missed |
| json_parse | 7 | unbox-scalar-tuple | `l_parseObj` | 0 | missed |
| json_parse | 11 | range-spec | `l_parseArr` | 0 | missed |
| kmeans | 1 | inline-cases | `l_IO_println___at___00main_spec__2` | 0 | noticed: output |
| kmeans | 2 | copy-forward | `l_IO_println___at___00main_spec__2` | 0 | noticed: output |
| knapsack | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| knapsack | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| merge_sort | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00randoms_spec__0___redArg` | 0 | noticed: output |
| merge_sort | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00randoms_spec__0___redArg` | 0 | noticed: output |
| merge_sort | 8 | perceus-reuse | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00randoms_spec__0___redArg` | 0 | noticed: output |
| order_report | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: exit code, output, error text |
| order_report | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: exit code, output, error text |
| order_report | 11 | range-spec | `l_List_foldl___at___00report_spec__3` | 0 | missed |
| poly_eval | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 1 | missed |
| poly_eval | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 1 | missed |
| poly_eval | 11 | range-spec | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | missed |
| prefix_sums | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | missed |
| prefix_sums | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | missed |
| prefix_sums | 11 | range-spec | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00queries_spec__0___redArg` | 0 | missed |
| priority_queue | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| priority_queue | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| records | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| records | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| rle | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00decode_spec__1___redArg` | 0 | noticed: output, error text |
| rle | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00decode_spec__1___redArg` | 0 | noticed: output, error text |
| rle | 11 | range-spec | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00makeData_spec__0___redArg` | 0 | missed |
| state_monad | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| state_monad | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| state_monad | 4 | scalar-join-args | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| state_monad | 5 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| state_monad | 6 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| state_monad | 7 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00program_spec__0___redArg` | 0 | missed |
| string_builder | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| string_builder | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| string_builder | 8 | perceus-reuse | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| string_builder | 11 | range-spec | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00build_spec__0___redArg` | 0 | missed |
| text_format | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | 1 | noticed: output |
| text_format | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg` | 1 | noticed: output |
| union_find | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| union_find | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| union_find | 4 | scalar-join-args | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00run_spec__0___redArg` | 0 | noticed: output |
| union_find | 5 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00run_spec__0___redArg` | 0 | noticed: output |
| union_find | 6 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00run_spec__0___redArg` | 0 | noticed: output |
| union_find | 7 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00run_spec__0___redArg` | 0 | noticed: output |
| union_find | 8 | perceus-reuse | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 4 | scalar-join-args | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 5 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 6 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 7 | unbox-scalar-tuple | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 8 | perceus-reuse | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg` | 0 | noticed: output |
| utf8_decode | 11 | range-spec | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00makeText_spec__0___redArg` | 0 | missed |
| wordcount | 1 | inline-cases | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00makeText_spec__0___redArg` | 0 | noticed: output |
| wordcount | 2 | copy-forward | `l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00makeText_spec__0___redArg` | 0 | noticed: output |
| wordcount | 11 | range-spec | `l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00count_spec__1_spec__3_spec__4___redArg` | 0 | missed |
