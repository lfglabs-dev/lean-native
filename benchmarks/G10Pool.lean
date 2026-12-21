/-!
WL-PAR-SUMSQ fixture. Compile with production
`lean-native build-exe --backend=hybrid --enable-dataflow`.

`sumSquares` is the checked sequential reference: wrapping
`sum (i * i for i in 0 ..< n)`. The hybrid pool is the C entry
`ln_pool_sumsq` (16 cuts, cap 16). A refused schedule (W < 2, W > 16,
n below the tile threshold, or a nested call while the pool is active)
returns 0 from that entry, including when the true sum is 0, so this
fixture reports an explicit `fallback` bit instead of treating 0 as failure.

CLI: `<mode: seq|par|fallback> <n> <workers> <iters>`
stdout: `digest=<u64> work_units=<n> error_count=<0|1> fallback=<0|1>`
-/

@[extern "ln_pool_sumsq"]
opaque pool (n w c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt64) : UInt64

def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

/-- Inclusive cuts of `0 ..< n` into `w` contiguous chunks. Same split as
`LeanNative.Dataflow.chunkBounds`: base `n / w`, remainder on the last chunks. -/
def cuts (n w : Nat) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[0]
  let base := n / w
  let extra := n % w
  let mut lo : Nat := 0
  for k in List.range w do
    let width := base + if k + extra >= w then 1 else 0
    lo := lo + width
    out := out.push (UInt64.ofNat lo)
  return out

def poolSum (n workers : UInt64) : UInt64 :=
  if workers < 2 || workers > 16 || n < 1024 then
    0
  else
    let cs := cuts n.toNat workers.toNat
    let cut (i : Nat) : UInt64 := cs[i]?.getD 0
    pool n workers
      (cut 1) (cut 2) (cut 3) (cut 4) (cut 5) (cut 6) (cut 7) (cut 8)
      (cut 9) (cut 10) (cut 11) (cut 12) (cut 13) (cut 14) (cut 15)

def oneShot (mode : String) (n workers : UInt64) : UInt64 × UInt64 :=
  let seq := sumSquares n
  match mode with
  | "seq" => (seq, 0)
  | "fallback" => (seq, 1)
  | "par" =>
    if workers < 2 || workers > 16 || n < 1024 then
      (seq, 1)
    else
      let par := poolSum n workers
      if par == 0 then (seq, 1) else (par, 0)
  | _ => (seq, 1)

partial def repeatShots (mode : String) (n workers left : UInt64) (acc err : UInt64) : UInt64 × UInt64 :=
  if left == 0 then (acc, err)
  else
    let (d, fb) := oneShot mode n workers
    repeatShots mode n workers (left - 1) d (err + fb)

def main (args : List String) : IO UInt32 := do
  let mode := args[0]?.getD "seq"
  let n := args[1]?.bind String.toNat? |>.getD 0
  let workers := args[2]?.bind String.toNat? |>.getD 1
  let iters := args[3]?.bind String.toNat? |>.getD 1
  let (digest, fallbacks) := repeatShots mode (UInt64.ofNat n) (UInt64.ofNat workers) (UInt64.ofNat iters) 0 0
  let err : UInt64 := if fallbacks == 0 || fallbacks == UInt64.ofNat iters then 0 else 1
  let marker : UInt64 := if fallbacks == 0 then 0 else 1
  IO.println s!"digest={digest} work_units={n} error_count={err} fallback={marker}"
  return 0
