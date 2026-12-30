# Ownership in the runtime functions

<!-- Made by verification/continuity/ownership.py --write from verification/continuity/ownership.json. -->

**Each row is an assumption about C code. No row is proved.** The theorems on the edges `opt`, `lower` and `heap` of the
[map](proof-continuity-map.md) need a table that says which references an outside function takes. This is that table for
101 of the 168 functions in `RuntimeAbi.lean`. Lean toolchain: `leanprover/lean4:v4.37.1`.

## What a row claims

`RowLaw` in `LeanNative/Proofs/Passes/OwnTable.lean`. For each call with this number of arguments, where the caller has
the references that the row asks for, holds every borrowed argument through something it keeps, and gives no pointer as a word:

- The call takes one reference of each `owned` argument, and none of a `borrowed` one.
- The result is a new reference for the caller (`object`), or no pointer (`word`).
- No cell that the caller can still reach has another tag, other fields or other scalars after the call.
- The fields of all cells are still pointers or small numbers.

A leak does not break the claim: it asks for enough references, not for the exact number.
`extOwnSig_tableSig` proves that all rows together give the premise `ExtOwnSig` of the theorems. For a function without a row
the table claims nothing, and the ownership check refuses a program part that calls it.

## Where a row comes from

- The marks are the `@&` marks of the `@[extern]` declarations in the toolchain, read by the compiler's own
  `getImpureSignature?` (`ReadMarks.lean`). If two declarations name one C function, they must agree.
- The body in `runtime/lean_native_rt.c` must be one call of the `lean_*` function of the same name, with the same arguments in the same order.
- `lean.h` has types such as `b_lean_obj_arg` for borrowed arguments. Where it has one, it must agree.
- Pointers and words must be as in `RuntimeAbi.lean`.
- The types in `runtime/lean_native_rt.c` are not a source. They say `lean_obj_arg` (owned) for many borrowed arguments,
  for example in `lean_native_rt_nat_sub`. To the C compiler the two are the same type.

## What the test sees

`ownership.py --test` calls the functions and looks at reference counts and contents: with arguments that others also hold,
and with owned arguments that only the call holds. It saw 124 of the 143 object arguments on the heap. The other
19 are marked "not seen": there the test gives only a small number, which has no count. The runs show single inputs, not all.
That a result is `owned` is seen only where the result is an element of an argument. Two controls with a wrong row must fail.

## The rows

| function | arguments | result | declaration | `lean.h` |
|---|---|---|---|---|
| `nat_add` | borrowed, borrowed | object | `Nat.add` | agrees |
| `nat_dec_eq` | borrowed, borrowed | word | `Nat.beq`, `Nat.decEq` | agrees |
| `nat_dec_le` | borrowed, borrowed | word | `Nat.ble`, `Nat.decLe` | agrees |
| `array_get_size` | borrowed | object | `Array.size` | agrees |
| `array_size` | borrowed | word | `Array.usize` | agrees |
| `array_uget` | borrowed, word | object | `Array.uget` | agrees |
| `array_propagate_mark` | borrowed, owned | object | `Array.propagateMark` | agrees |
| `array_to_list` | owned | object | `Array.toList` | agrees |
| `mk_empty_array_with_capacity` | borrowed (not seen) | object | `Array.emptyWithCapacity`, `Array.mkEmpty` | agrees |
| `mk_empty_byte_array` | borrowed (not seen) | object | `ByteArray.emptyWithCapacity` | agrees |
| `byte_array_push` | owned, word | object | `ByteArray.push` | agrees |
| `byte_array_size` | borrowed | object | `ByteArray.size` | agrees |
| `sarray_size` | borrowed | word | `ByteArray.usize`, `FloatArray.usize` | agrees |
| `byte_array_uget` | borrowed, word | word | `ByteArray.uget` | agrees |
| `byte_array_get` | borrowed, borrowed | word | `ByteArray.get!` | agrees |
| `byte_array_fget` | borrowed, borrowed (not seen) | word | `ByteArray.get` | agrees |
| `byte_array_uset` | owned, word, word | object | `ByteArray.uset` | agrees |
| `byte_array_set` | owned, borrowed, word | object | `ByteArray.set!` | agrees |
| `byte_array_fset` | owned, borrowed (not seen), word | object | `ByteArray.set` | agrees |
| `array_push` | owned, owned | object | `Array.push` | agrees |
| `array_fget` | borrowed, borrowed (not seen) | object | `Array.getInternal` | agrees |
| `array_get` | borrowed, borrowed, borrowed | object | `Array.get!Internal` | agrees |
| `array_fset` | owned, borrowed (not seen), owned | object | `Array.set` | agrees |
| `array_set` | owned, borrowed, owned | object | `Array.set!` | agrees |
| `array_uset` | owned, word, owned | object | `Array.uset` | agrees |
| `array_pop` | owned | object | `Array.pop` | agrees |
| `array_fswap` | owned, borrowed (not seen), borrowed (not seen) | object | `Array.swap` | agrees |
| `array_swap` | owned, borrowed, borrowed | object | `Array.swapIfInBounds` | agrees |
| `mk_array` | owned (not seen), owned | object | `Array.replicate` | agrees |
| `nat_sub` | borrowed, borrowed | object | `Nat.sub` | agrees |
| `nat_mul` | borrowed, borrowed | object | `Nat.mul` | agrees |
| `nat_div` | borrowed, borrowed | object | `Nat.div` | agrees |
| `nat_mod` | borrowed, borrowed | object | `Nat.mod` | agrees |
| `nat_dec_lt` | borrowed, borrowed | word | `Nat.decLt` | agrees |
| `nat_land` | borrowed, borrowed | object | `Nat.land` | agrees |
| `nat_lor` | borrowed, borrowed | object | `Nat.lor` | agrees |
| `nat_lxor` | borrowed, borrowed | object | `Nat.xor` | agrees |
| `nat_shiftl` | borrowed, borrowed (not seen) | object | `Nat.shiftLeft` | agrees |
| `nat_shiftr` | borrowed, borrowed | object | `Nat.shiftRight` | agrees |
| `usize_of_nat` | borrowed | word | `USize.ofNat`, `USize.ofNat32`, `USize.ofNatLT` | agrees |
| `uint64_to_nat` | word | object | `UInt64.toBitVec`, `UInt64.toNat` | no object argument |
| `uint32_to_nat` | word | object | `UInt32.toBitVec`, `UInt32.toNat` | no object argument |
| `uint8_to_nat` | word | object | `UInt8.toBitVec`, `UInt8.toNat` | no object argument |
| `usize_to_nat` | word | object | `USize.toBitVec`, `USize.toNat` | no object argument |
| `uint64_of_nat` | borrowed | word | `UInt64.ofNat`, `UInt64.ofNatLT` | agrees |
| `uint32_of_nat` | borrowed | word | `Char.ofNatAux`, `UInt32.ofNat`, `UInt32.ofNatLT` | agrees |
| `uint8_of_nat` | borrowed | word | `UInt8.ofNat`, `UInt8.ofNatLT` | agrees |
| `array_mk` | owned | object | `Array.mk` | agrees |
| `byte_array_copy_slice` | borrowed, owned (not seen), owned, owned (not seen), owned (not seen), word | object | `ByteArray.copySlice` | silent on argument 1, 2, 3, 4, 5 |
| `byte_array_mk` | owned | object | `ByteArray.mk` | agrees |
| `int32_dec_eq` | word, word | word | `Int32.decEq` | no object argument |
| `int32_of_int` | borrowed | word | `Int32.ofInt` | agrees |
| `int32_to_int` | word | object | `Int32.toInt` | no object argument |
| `int64_of_int` | borrowed | word | `Int64.ofInt` | agrees |
| `int_add` | borrowed, borrowed | object | `Int.add` | agrees |
| `int_dec_eq` | borrowed, borrowed | word | `Int.decEq` | agrees |
| `int_dec_le` | borrowed, borrowed | word | `Int.decLe` | agrees |
| `int_dec_lt` | borrowed, borrowed | word | `Int.decLt` | agrees |
| `int_dec_nonneg` | borrowed | word | `Int.decNonneg` | agrees |
| `int_div` | borrowed, borrowed | object | `Int.tdiv` | agrees |
| `int_ediv` | borrowed, borrowed | object | `Int.ediv` | agrees |
| `int_emod` | borrowed, borrowed | object | `Int.emod` | agrees |
| `int_mod` | borrowed, borrowed | object | `Int.tmod` | agrees |
| `int_mul` | borrowed, borrowed | object | `Int.mul` | agrees |
| `int_neg` | borrowed | object | `Int.neg` | agrees |
| `int_sub` | borrowed, borrowed | object | `Int.sub` | agrees |
| `nat_abs` | borrowed | object | `Int.natAbs` | agrees |
| `nat_gcd` | borrowed, borrowed | object | `Nat.gcd` | agrees |
| `nat_log2` | borrowed | object | `Nat.log2` | agrees |
| `nat_pow` | borrowed, borrowed (not seen) | object | `Nat.pow` | agrees |
| `nat_to_int` | owned | object | `Int.ofNat` | agrees |
| `obj_tag_nat` | borrowed | object | `getObjTagNat` | agrees |
| `sarray_dec_eq` | borrowed, borrowed | word | `ByteArray.beq`, `ByteArray.decEq` | agrees |
| `string_append` | owned, borrowed | object | `String.Internal.append`, `String.append` | agrees |
| `string_dec_eq` | borrowed, borrowed | word | `String.decEq` | agrees |
| `string_dec_lt` | borrowed, borrowed | word | `String.decidableLT` | agrees |
| `string_from_utf8_unchecked` | owned | object | `String.ofByteArray` | silent on argument 1 |
| `string_hash` | borrowed | word | `String.hash` | agrees |
| `string_length` | borrowed | object | `String.Internal.length`, `String.length` | agrees |
| `string_memcmp` | borrowed, borrowed, borrowed (not seen), borrowed (not seen), borrowed (not seen) | word | `String.Slice.Pattern.Internal.memcmpStr` | agrees |
| `string_mk` | owned | object | `String.mk`, `String.ofList` | agrees |
| `string_push` | owned, word | object | `String.push` | agrees |
| `string_to_utf8` | owned | object | `String.toByteArray` | silent on argument 1 |
| `string_utf8_byte_size` | borrowed | object | `String.utf8ByteSize` | agrees |
| `string_utf8_get` | borrowed, borrowed | word | `String.Internal.get`, `String.Pos.Raw.get`, `String.get` | agrees |
| `string_utf8_get_fast` | borrowed, borrowed (not seen) | word | `String.Pos.Raw.get'`, `String.decodeChar`, `String.get'` | agrees |
| `string_utf8_next` | borrowed, borrowed | object | `String.Internal.next`, `String.Pos.Raw.next`, `String.next` | agrees |
| `string_utf8_next_fast` | borrowed, borrowed (not seen) | object | `String.Pos.Raw.next'`, `String.Pos.next`, `String.next'` | agrees |
| `string_validate_utf8` | borrowed | word | `ByteArray.validateUTF8` | silent on argument 1 |
| `uint16_shift_left` | word, word | word | `UInt16.shiftLeft` | no object argument |
| `uint16_shift_right` | word, word | word | `UInt16.shiftRight` | no object argument |
| `uint16_to_nat` | word | object | `UInt16.toBitVec`, `UInt16.toNat` | no object argument |
| `uint16_to_uint32` | word | word | `UInt16.toUInt32` | no object argument |
| `uint16_to_uint8` | word | word | `UInt16.toUInt8` | no object argument |
| `uint32_complement` | word | word | `UInt32.complement` | no object argument |
| `uint32_to_usize` | word | word | `UInt32.toUSize` | no object argument |
| `uint64_mix_hash` | word, word | word | `mixHash` | no object argument |
| `uint8_shift_left` | word, word | word | `UInt8.shiftLeft` | no object argument |
| `uint8_shift_right` | word, word | word | `UInt8.shiftRight` | no object argument |
| `uint8_to_uint16` | word | word | `UInt8.toUInt16` | no object argument |
| `uint8_to_uint32` | word | word | `UInt8.toUInt32` | no object argument |

## Functions without a row

Nothing is claimed for these.

**48: No `@[extern]` declaration of the toolchain names this function, so there is no mark to read.**

`box`, `unbox`, `box_uint32`, `unbox_uint32`, `box_uint64`, `unbox_uint64`, `box_usize`, `unbox_usize`, `inc`, `dec`, `inc_ref`, `dec_ref`, `obj_tag`, `alloc_ctor`, `reuse_or_alloc_ctor`, `ctor_num_objs`, `ctor_get`, `ctor_set`, `ctor_set_tag`, `del_object`, `ctor_get_uint8`, `ctor_set_uint8`, `ctor_get_uint16`, `ctor_set_uint16`, `ctor_get_uint32`, `ctor_set_uint32`, `ctor_get_uint64`, `ctor_set_uint64`, `ptr_eq`, `ctor_set_usize`, `alloc_closure`, `closure_set`, `apply_1`, `apply_2`, `apply_3`, `apply_4`, `apply_5`, `apply_6`, `apply_7`, `apply_8`, `apply_9`, `apply_10`, `apply_11`, `apply_12`, `apply_13`, `apply_14`, `apply_15`, `apply_16`

**13: The declaration takes the world (`IO`, `ST`). The law of a row says that no cell changes that the caller can still reach. A mark does not say that, and `ST.Ref` functions that write break it.**

`st_mk_ref`, `st_ref_get`, `st_ref_swap`, `st_ref_take`, `get_stderr`, `get_stdin`, `get_stdout`, `io_getenv`, `io_mono_ms_now`, `io_mono_nanos_now`, `io_rename`, `st_ref_ptr_eq`, `st_ref_put`

**2: The shim has code of its own, or is defined another way, so the declaration does not describe it.**

`is_scalar`, `is_exclusive_obj`

**1: Two declarations for the same C function have different marks.**

`string_utf8_set`

**3: The result is borrowed: `lean.h` says so, or the name ends in `_borrowed`. For `lean_array_fget_borrowed` and `lean_array_get_borrowed` the type in `lean.h` says owned; the code takes no reference. Each row says that the result is owned, so the row with the real mark would be false (`giveBorrowed_not_rowLaw`).**

`array_uget_borrowed`, `array_fget_borrowed`, `array_get_borrowed`
