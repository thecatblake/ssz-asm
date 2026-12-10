module

public import Kraken.X64.Parser
public meta import Kraken.X64.Parser

/-!
# Reading the shared assembly sources

`include_asm "asm/foo.S"` reads an AT&T-syntax file and elaborates it into a Kraken `Program`.

Unlike Kraken's `include_x64`, nothing is stripped: every line of the file is parsed, including
`.long` data words. The files under `asm/` therefore contain only what both Kraken and the LLVM
assembler understand (labels, instructions, `.long`, `#` comments); linker-facing directives such
as `.globl` live in the Rust wrapper, outside the proven text.

The path is relative to the directory `lean` runs in, which under `lake build` is the package root.
-/

namespace SszAsm

open Lean Elab Term

/-- Read an x86-64 assembly file and elaborate all of it into a Kraken `Program`. -/
elab "include_asm" path:str : term => do
  let content ← IO.FS.readFile path.getString
  withRef path <| Kraken.X64.Parser.elabX64 content

end SszAsm
