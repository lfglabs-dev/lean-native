import Plans.ByteLoops

/-!
# Bytes that compute the functions of `ByteLoops.lean`

Made by `test/bytes.sh`; every number is what the proved lowering gives. Each theorem is `computes_found`, the class theorem, for one loop. Nothing in the
proofs depends on which function it is: the kernel runs the search and the checker of the entry.
-/

namespace Entry

/-- The entry of `crcLoop`, as a number: the first byte is the lowest one. -/
def crc32Number : Nat :=
  0xc300000000ba00000000b8c300000001bac37e0f4866f88948cf3148ffffffffb9fffffe73820fde394801c68348df314cd7894c08ebc149fb8949da314dcb2149edb88320b9db89451ffbc14920fbc14920e3c149db894518e3c149000000ffe38149c3314dfb8949da314d76dc4190e38149db89451ffbc14920fbc14920e3c149db894519e3c149000000ffe38149c3314dfb8949da314d3b6e20c8e38149db89451ffbc14920fbc14920e3c149db89451ae3c149000000ffe38149c3314dfb8949da314d1db71064e38149db89451ffbc14920fbc14920e3c149db89451be3c149000000ffe38149c3314dfb8949da314d0edb8832e38149db89451ffbc14920fbc14920e3c149db89451ce3c149000000ffe38149c3314dfb8949da314d076dc419e38149db89451ffbc14920fbc14920e3c149db89451de3c149000000ffe38149c3314dfb8949da314dcb2149ee0e612cb9db89451ffbc14920fbc14920e3c149db89451ee3c149000000ffe38149c3314dfb894900f28349da894d77073096e38149db89451ffbc14920fbc14920e3c149db89451fe3c149000000ffe38149c3314dfb89493104b60f4d00000184e900000000beffffffffbff38948f98949c36e0f4866000001bd850f03fa834903e28349d2894918c78348

/-- **These 477 bytes compute `crc32`.** -/
theorem crc32_computes : ComputesWord 477 crc32Number 3 crc32 := computes_found (name := "crc32") crc32_is no_fast (by decide +kernel)

/-- The entry of `castagnoliLoop`, as a number: the first byte is the lowest one. -/
def crc32cNumber : Nat :=
  0xc300000000ba00000000b8c300000001bac37e0f4866f88948cf3148ffffffffb9fffffe70820fde394801c68348df314cd7894c08ebc149fb8949da314dcb214982f63b78b9db89451ffbc14920fbc14920e3c149db894518e3c149000000ffe38149c3314dfb8949da314d417b1dbce38149db89451ffbc14920fbc14920e3c149db894519e3c149000000ffe38149c3314dfb8949da314d20bd8edee38149db89451ffbc14920fbc14920e3c149db89451ae3c149000000ffe38149c3314dfb8949da314d105ec76fe38149db89451ffbc14920fbc14920e3c149db89451be3c149000000ffe38149c3314dfb8949da314dcb21498ad958cfb9db89451ffbc14920fbc14920e3c149db89451ce3c149000000ffe38149c3314dfb8949da314dcb2149c79a971fb9db89451ffbc14920fbc14920e3c149db89451de3c149000000ffe38149c3314dfb8949da314dcb2149e13b70f7b9db89451ffbc14920fbc14920e3c149db89451ee3c149000000ffe38149c3314dfb894900f28349da894dcb2149f26b8303b9db89451ffbc14920fbc14920e3c149db89451fe3c149000000ffe38149c3314dfb89493104b60f4d00000187e900000000beffffffffbff38948f98949c36e0f4866000001c0850f03fa834903e28349d2894918c78348

/-- **These 480 bytes compute `crc32c`.** -/
theorem crc32c_computes : ComputesWord 480 crc32cNumber 3 crc32c := computes_found (name := "crc32c") crc32c_is no_fast (by decide +kernel)

/-- The entry of `hashLoop`, as a number: the first byte is the lowest one. -/
def hashNumber : Nat :=
  0xc300000000ba00000000b8c300000001bac37e0f4866f88948f78948a072df394801c78348f689d6014cd3450f4dc2894d00fa8349db894520c38349c3894dda214dd9460f4c00000000bb4100000001b95af88349d1460f4c00000000ba4100000001b9c0394c00000041b8f689f1af0f4800000021b93904b60f4d5beb00000000bf00001505bef38948f98949c36e0f486600000088850f03fa834903e28349d2894918c78348

/-- **These 168 bytes compute `hashLower`.** -/
theorem hash_computes : ComputesWord 168 hashNumber 3 hashLower := computes_found (name := "hash") hash_is no_fast (by decide +kernel)

/-- The entry of `adlerLoop`, as a number: the first byte is the lowest one. -/
def adlerNumber : Nat :=
  0xc300000000ba00000000b8c300000001baf88948f70948ff8910e7c148d7894cb472cb394d01c38349d7460f4cd0394c0000fff1b8ff890000fff1ef8148d7894cfa8941f70148d7894cf7460f48f039480000fff1b8ff890000fff1ef8148f78948fe89f70148183cb60f4b47eb00000000bb4100000000ba4100000001bef18949f889497a7503fa834903e28349d2894918c78348

/-- **These 150 bytes compute `adler`.** -/
theorem adler_computes : ComputesWord 150 adlerNumber 3 adler := computes_found (name := "adler") adler_is no_fast (by decide +kernel)

end Entry
