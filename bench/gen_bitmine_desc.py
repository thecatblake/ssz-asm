import sys, struct
sys.path.insert(0, sys.argv[1])
import descriptor
from ssz.uint import Uint64
from ssz.byte_arrays import ByteVector, ByteList
from ssz.container import Container

def BV(n): return type(f"Bytes{n}", (ByteVector,), {"LENGTH": n})
def BL(n): return type(f"ByteList{n}", (ByteList,), {"LIMIT": n})
Bytes32 = BV(32)
class Checkpoint(Container):
    epoch: Uint64
    root: Bytes32

types = [("U64", Uint64), ("BYTES32", Bytes32), ("CHECKPOINT", Checkpoint),
         ("BYTES96", BV(96)), ("BYTES4096", BV(4096)),
         ("BYTELIST_2P30", BL(2**30))]
print("// Type descriptors written by bitminetech/asm-ssz tests/generator/descriptor.py (17375d1).")
for name, t in types:
    b = descriptor.build(t)
    words = struct.unpack("<%dQ" % (len(b)//8), b)
    print(f"pub static {name}: [u64; {len(words)}] = [{', '.join(hex(w) for w in words)}];")
