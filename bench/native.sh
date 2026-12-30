#!/bin/sh
# Assemble the two assembly libraries for the bench.
# Usage: bench/native.sh OUT_DIR
#
#   libsszasm_ours.a     asm/ssz.s of this repository, as it is
#   libsszasm_bitmine.a  bitminetech/asm-ssz and its SHA-256 from asm-crypto, at the pinned
#                        commits, with every symbol prefixed by bm_ (both libraries define
#                        ssz_hash_pair)
#
# CLANG, LD and OBJCOPY choose the tools; TARGET adds a --target for a cross build.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
out=$1
mkdir -p "$out"
out=$(cd "$out" && pwd)
CLANG=${CLANG:-clang}
LD=${LD:-ld}
OBJCOPY=${OBJCOPY:-objcopy}
AR=${AR:-ar}
target=${TARGET:+--target=$TARGET}

fetch() {  # fetch DIR URL COMMIT
    if [ "$(git -C "$1" rev-parse HEAD 2>/dev/null)" != "$3" ]; then
        rm -rf "$1"
        git init -q "$1"
        git -C "$1" fetch -q --depth 1 "$2" "$3"
        git -C "$1" checkout -q FETCH_HEAD
    fi
}
ssz=$out/src/asm-ssz
crypto=$out/src/asm-crypto
fetch "$ssz" https://github.com/bitminetech/asm-ssz 17375d18046f3a3b69b121da2156db6058699504
fetch "$crypto" https://github.com/bitminetech/asm-crypto 160e3959870a236ec4affc7b8c9d89bd58dbb77e

$CLANG $target -c "$root/asm/ssz.s" -o "$out/ours.o"
rm -f "$out/libsszasm_ours.a"
$AR rcs "$out/libsszasm_ours.a" "$out/ours.o"

# The same commands as asm-ssz platform/linux/build.sh.
$CLANG $target -march=x86-64 -I"$ssz/include" -I"$ssz/platform/linux" \
    -c "$ssz/asm/core/x86_64/ssz.s" -o "$out/bm_ssz.o"
$CLANG $target -march=x86-64 -I"$crypto/include" -I"$crypto/platform/linux" \
    -c "$crypto/asm/core/x86_64/sha256.s" -o "$out/bm_sha256.o"
$LD -r "$out/bm_ssz.o" "$out/bm_sha256.o" -o "$out/bm.o"
$OBJCOPY --prefix-symbols=bm_ "$out/bm.o"
rm -f "$out/libsszasm_bitmine.a"
$AR rcs "$out/libsszasm_bitmine.a" "$out/bm.o"
