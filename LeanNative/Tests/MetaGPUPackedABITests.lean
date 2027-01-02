import LeanNative.GPU.Meta.PackedABI

open LeanNative.GPU.Meta.PackedABI

#check (levelTag_roundtrip_and_invalid_rejected :
  (∀ t : LevelTag, LevelTag.ofUInt64? t.toUInt64 = some t) ∧
  LevelTag.ofUInt64? 6 = none ∧ LevelTag.ofUInt64? 15 = none)
#check (exprTag_roundtrip_and_invalid_rejected :
  (∀ t : ExprTag, ExprTag.ofUInt64? t.toUInt64 = some t) ∧
  ExprTag.ofUInt64? 12 = none ∧ ExprTag.ofUInt64? 15 = none)
#check (metaTrapOp_roundtrip_and_invalid_rejected :
  (∀ op : MetaTrapOp, MetaTrapOp.ofUInt8? op.toUInt8 = some op) ∧
  MetaTrapOp.ofUInt8? 14 = none ∧ MetaTrapOp.ofUInt8? 255 = none)
#check packedExpr_bitfield_isolation_witness
#check packedFlatOp_bitfield_isolation_witness
#check mgpuABI_layout_alignment_and_slab_bounds

#print axioms levelTag_roundtrip_and_invalid_rejected
#print axioms exprTag_roundtrip_and_invalid_rejected
#print axioms metaTrapOp_roundtrip_and_invalid_rejected
#print axioms packedExpr_bitfield_isolation_witness
#print axioms packedFlatOp_bitfield_isolation_witness
#print axioms mgpuABI_layout_alignment_and_slab_bounds

def smokeTestPackedABI : Bool :=
  let pl := PackedLevel.pack .succ 0x20000005 0x00000007
  pl.tag? == some .succ && pl.refA.isLocal && pl.refB.isPersistent &&
  (ArenaRef.mkLocal 42).isLocal && (ArenaRef.mkLocal 42).index == 42

#guard smokeTestPackedABI = true
