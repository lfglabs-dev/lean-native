# usage: optll.sh DIR out.ll : the same call as compileWithRuntime (BuildExe.lean:963-970), but LLVM text instead of an object
set -e; C=$(lean --print-prefix)/bin/clang; $C -S -emit-llvm -O3 -Xclang -mlink-bitcode-file -Xclang $1/lnir.bc -Xclang -mlink-builtin-bitcode -Xclang $1/lean_native_rt.bc -x c $1/empty.c -o $2 
