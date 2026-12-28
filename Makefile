# Checks that go beyond `lake build`.  Run `lake exe cache get && lake build` first.
#
#   make check     no sorry/axiom, asm/ssz.s is the verified program
#   make test      differential test against EthLib (needs an x86-64 CPU with SHA-NI)
#   make test-qemu the same under qemu-user, for machines without one
#   make emit      regenerate asm/ssz.s

CC ?= cc
CFLAGS ?= -O1 -Wall -Wextra -Werror
LEAN_SOURCES := SszAsm.lean $(shell find SszAsm -name '*.lean')

.PHONY: check audit asm-check emit vectors test test-qemu clean

check: audit asm-check

# No `sorry`, no `axiom`, no `native_decide`.  (That the theorems depend on the three
# standard axioms only is checked by `lake build` itself: see SszAsm/Axioms.lean.)
audit:
	@! grep -nwE 'sorry|axiom|native_decide|admit|unsafe|implemented_by|extern' $(LEAN_SOURCES) \
	  | grep -v '^SszAsm/Axioms.lean:.*depends on axioms\|^SszAsm/Axioms.lean:.*#print axioms\|standard axioms\|^SszAsm/Axioms.lean:[0-9]*:# Axiom audit'
	@echo "audit: no sorry / axiom / native_decide in $(words $(LEAN_SOURCES)) files"

# The assembly that is assembled and run is the program the theorems are about:
# 1. printing the verified program reproduces asm/ssz.s byte for byte;
# 2. parsing asm/ssz.s with Kraken's parser gives back the verified program.
asm-check:
	@mkdir -p build
	lake env lean --run scripts/Emit.lean > build/ssz.emitted.s
	cmp build/ssz.emitted.s asm/ssz.s
	lake env lean scripts/Roundtrip.lean

emit:
	lake env lean --run scripts/Emit.lean > asm/ssz.s

vectors:
	@mkdir -p build
	lake env lean --run scripts/Vectors.lean > build/vectors.txt
	@! grep -q 'SPEC-ERROR\|error' build/vectors.txt
	@wc -l < build/vectors.txt | xargs echo "vectors from EthLib:"

build/difftest: test/difftest.c test/ssz.h asm/ssz.s
	@mkdir -p build
	$(CC) $(CFLAGS) -o $@ test/difftest.c asm/ssz.s

test: build/difftest
	@test -f build/vectors.txt || $(MAKE) vectors
	build/difftest build/vectors.txt

test-qemu: CFLAGS += -static
test-qemu: build/difftest
	@test -f build/vectors.txt || $(MAKE) vectors
	qemu-x86_64 -cpu max build/difftest build/vectors.txt

clean:
	rm -rf build
