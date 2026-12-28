import SszAsm.Lib
import Kraken.X64.PrintATT

/-!
# The assembly source of the library

`source` is the text of the verified program in AT&T syntax, as printed by Kraken.
`scripts/Emit.lean` writes it to `asm/ssz.s`.
-/

namespace SszAsm.Lib

/-- The verified program as GNU assembler source. -/
def source : String := Kraken.X64.toATT lib

end SszAsm.Lib
