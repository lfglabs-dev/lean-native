#!/bin/bash
# The effect check in a process of its own, on small programs. The C text is the one that stock Lean makes while it elaborates the program.
cd "$(dirname "$0")"; W=$PWD/.lake/effect; rm -rf $W; mkdir -p $W; export LEAN_NUM_THREADS=4 LEAN_ABORT_ON_PANIC=1
one() { # NAME WANTED, the program on stdin
  mkdir -p $W/$1; cat > $W/$1/Main.lean
  lake env lean --root=$W/$1 -o $W/$1/Main.olean -c $W/$1/Main.c $W/$1/Main.lean > $W/$1/log 2>&1 || { echo "$1: NOT compiled"; head -5 $W/$1/log; return; }
  [ -n "$3" ] && sed -i "$3" $W/$1/Main.c
  /usr/bin/time -f "%e s %M kB" .lake/build/bin/effect $W/$1/Main.olean f l_f $W/$1/Main.c > $W/$1/out 2>&1
  r=$(cat $W/$1/out | tr '\n' ' ' | cut -c1-420); case $r in *$2*) echo "ok   $1: $r";; *) echo "BAD  $1 (wanted $2): $r";; esac
}
F='def f (xs : Array UInt32) : Array UInt32 := xs.filter'
one plain ACCEPTED <<< "$F (fun x => x % 3 == 0)
def main : IO Unit := IO.println (repr (f #[1,2,3]))"
one helper ACCEPTED <<< "def third (x : UInt32) : Bool := x % 3 == 0
$F third
def main : IO Unit := IO.println (repr (f #[1,2,3]))"
one inline ACCEPTED <<< "@[inline] def third (x : UInt32) : Bool := x % 3 == 0
$F (fun x => third x)
def main : IO Unit := IO.println (repr (f #[1,2,3]))"
one trace "reaches dbgTrace" <<< "$F (fun x => dbgTrace \"seen\" fun _ => x % 3 == 0)"
one panic "reaches mkPanic" <<< "$F (fun x => if x == 7 then panic! \"seven\" else x % 3 == 0)"
one implemented_by "l_third: 0 definitions" <<< "def loud (x : UInt32) : Bool := dbgTrace \"seen\" fun _ => x % 3 == 0
@[implemented_by loud] def third (x : UInt32) : Bool := x % 3 == 0
$F third"
one csimp "not what" <<< "@[noinline] def third (x : UInt32) : Bool := x % 3 == 0
def loud (x : UInt32) : Bool := dbgTrace \"seen\" fun _ => x % 3 == 0
@[csimp] theorem t : @third = @loud := rfl
$F (fun x => third x)"
one extern "l_third: 0 definitions" <<< "@[extern \"third\"] def third (x : UInt32) : Bool := x % 3 == 0
$F third"
one two_parameters "2 parameters" <<< "def f (n : Nat) (xs : Array UInt32) : Array UInt32 := xs.filter (fun x => x % 3 == 0 && n == 0)"
one changed_text "not what" "s/lean_uint32_mod/lean_uint32_div/" <<< "$F (fun x => x % 3 == 0)"
one imports_lean "imports Lean" <<< "import Lean.Compiler.LCNF.PassManager
open Lean Compiler LCNF
$F (fun x => x % 3 == 0)"
one capacity "a capacity" <<< "def f (xs : Array UInt32) : Array UInt32 := xs.foldl (fun a x => if x % 3 == 0 then a.push x else a) (Array.mkEmpty xs.size)"
one second_in_file ACCEPTED <<< "def g (xs : Array UInt32) : Array UInt32 := xs.map (· + 1)
$F (fun x => x % 3 == 0)
def main : IO Unit := IO.println (repr (f (g #[1,2,3])))"
one big_constant "a capacity" <<< "def f (xs : Array UInt32) : Array UInt32 := xs.foldl (fun a x => if x % 3 == 0 then a.push x else a) (Array.mkEmpty 1000000000000)"
one boxed_constant "data that is not constant" <<< "def f (xs : Array UInt32) : Array UInt32 := (xs.push 3).filter (fun x => x % 3 == 0)"
