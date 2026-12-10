module

/-!
# SHA-256 (FIPS 180-4)

A direct transcription of the Secure Hash Standard, FIPS PUB 180-4, restricted to SHA-256 and to
messages that are whole bytes. Section numbers refer to that document. Nothing here depends on
Kraken: this file is the specification the assembly is proved against, and it is part of the
trusted base. The test vectors at the end are checked when the file is compiled.
-/

@[expose] public section

namespace SszAsm.Sha256

/-- A 32-bit word (§2.1). Addition of words is modulo 2³² (§3.2). -/
abbrev Word := BitVec 32

/-! ## Functions (§4.1.2) -/

def ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigSigma0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def bigSigma1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def smallSigma0 (x : Word) : Word := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3
def smallSigma1 (x : Word) : Word := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

/-! ## Constants (§4.2.2) -/

def K : List Word := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-! ## Hash values -/

/-- The eight working variables `a` to `h`, which also serve as the hash value `H⁽ⁱ⁾₀..₇`. -/
structure Hash where
  (a b c d e f g h : Word)
  deriving DecidableEq, Repr

/-- The initial hash value `H⁽⁰⁾` (§5.3.3). -/
def H0 : Hash :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-! ## Preprocessing (§5) -/

/-- The big-endian word made of four bytes, most significant first (§3.1). -/
def be32 (b0 b1 b2 b3 : UInt8) : Word := b0.toBitVec ++ b1.toBitVec ++ b2.toBitVec ++ b3.toBitVec

/-- The four bytes of a word, most significant first. -/
def Word.toBytes (w : Word) : List UInt8 :=
  [⟨w.extractLsb' 24 8⟩, ⟨w.extractLsb' 16 8⟩, ⟨w.extractLsb' 8 8⟩, ⟨w.extractLsb' 0 8⟩]

/-- Padding (§5.1.1): a `1` bit, then `0` bits up to 56 bytes modulo 64, then the length of the
message in bits as a 64-bit big-endian integer. -/
def pad (msg : List UInt8) : List UInt8 :=
  let zeros := (64 - (msg.length + 9) % 64) % 64
  let bits : BitVec 64 := BitVec.ofNat 64 (8 * msg.length)
  msg ++ [0x80] ++ List.replicate zeros 0 ++
    (List.range 8).map fun i => ⟨bits.extractLsb' (8 * (7 - i)) 8⟩

/-- The sixteen words `M⁽ⁱ⁾₀..₁₅` of a 64-byte block (§5.2.1). -/
def blockWords (block : List UInt8) : List Word :=
  (List.range 16).map fun i =>
    be32 (block.getD (4 * i) 0) (block.getD (4 * i + 1) 0) (block.getD (4 * i + 2) 0)
      (block.getD (4 * i + 3) 0)

/-! ## Hash computation (§6.2.2) -/

/-- Step 1: the message schedule `W₀..₆₃`. The first sixteen words are the block, and
`Wₜ = σ₁(Wₜ₋₂) + Wₜ₋₇ + σ₀(Wₜ₋₁₅) + Wₜ₋₁₆` for the rest. -/
def schedule (m : List Word) : List Word :=
  (List.range 48).foldl (fun w _ =>
    let t := w.length
    w ++ [smallSigma1 (w.getD (t - 2) 0) + w.getD (t - 7) 0 + smallSigma0 (w.getD (t - 15) 0)
      + w.getD (t - 16) 0]) m

/-- Step 3 for one `t`, given `Kₜ` and `Wₜ`. -/
def round (s : Hash) (k w : Word) : Hash :=
  let t1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + k + w
  let t2 := bigSigma0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- Steps 2 and 3: the working variables after the first `n` rounds, starting from `s`. -/
def rounds (w : List Word) (s : Hash) (n : Nat) : Hash :=
  (List.range n).foldl (fun s t => round s (K.getD t 0) (w.getD t 0)) s

/-- Step 4: the next intermediate hash value. -/
def Hash.add (x y : Hash) : Hash :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

/-- The compression function: the hash value after processing one block of sixteen words. -/
def compress (h : Hash) (m : List Word) : Hash :=
  (rounds (schedule m) h 64).add h

/-- The message digest: the final hash value as 32 bytes. -/
def Hash.toBytes (h : Hash) : List UInt8 :=
  h.a.toBytes ++ h.b.toBytes ++ h.c.toBytes ++ h.d.toBytes ++
    h.e.toBytes ++ h.f.toBytes ++ h.g.toBytes ++ h.h.toBytes

/-- The 64-byte blocks of a padded message. -/
def blocks (bytes : List UInt8) : List (List UInt8) :=
  (List.range (bytes.length / 64)).map fun i => (bytes.drop (64 * i)).take 64

/-- SHA-256 of a message of whole bytes. -/
def sha256 (msg : List UInt8) : List UInt8 :=
  ((blocks (pad msg)).foldl (fun h block => compress h (blockWords block)) H0).toBytes

/-! ## Test vectors

`"abc"` and the 56-byte two-block message are from FIPS 180-4's example computations (also RFC 6234);
the empty message and 64 zero bytes (the SSZ `hash_pair` of two zero chunks) are well known. -/

private def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

#guard hex (sha256 []) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex (sha256 "abc".toUTF8.toList) ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.toList) ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hex (sha256 (List.replicate 64 0)) ==
  "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b"
#guard hex (sha256 (List.replicate 1000 0x61)) ==
  "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

end SszAsm.Sha256
