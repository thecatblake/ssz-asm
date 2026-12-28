import SszAsm.Lib
import Kraken.X64.PrintATT
import Kraken.X64.Parser

/-!
# The assembly file parses back to the verified program

Reads `asm/ssz.s`, parses the text between the two markers with Kraken's parser, and checks
that the result is `SszAsm.Lib.lib`, the program the theorems are about.  This is a second,
independent check next to the byte-for-byte comparison with the printer's output.

Run from the repository root: `lake env lean scripts/Roundtrip.lean`
-/

open Lean Meta

#eval show MetaM Unit from do
  let text ← IO.FS.readFile "asm/ssz.s"
  let lines := text.splitOn "\n"
  let body := (lines.dropWhile (! ·.startsWith "# BEGIN verified program")).drop 1
    |>.takeWhile (! ·.startsWith "# END verified program")
  if body.isEmpty then throwError "asm/ssz.s: markers not found"
  let parsed ← Kraken.X64.Parser.Meta.parse ("\n".intercalate body)
  unless parsed == SszAsm.Lib.lib do
    throwError "asm/ssz.s does not parse to SszAsm.Lib.lib"
  IO.println s!"asm/ssz.s parses to SszAsm.Lib.lib ({parsed.length} directives)"
