//! SSZ merkleization primitives backed by hand-written x86-64 assembly.
//!
//! The assembly lives in `asm/*.S` and is the very text that the Lean proofs in
//! `SszAsm/` are about (see the README for what is proved and what is trusted).
//! On `x86_64` this crate assembles those files with `global_asm!` and calls
//! them through safe wrappers; everywhere else, and on x86-64 CPUs without the
//! SHA extensions for [`hash_pair`], it uses the implementations in
//! [`portable`].
//!
//! Enable the `force-portable` feature to never use the assembly.

/// A 32-byte Merkle chunk.
pub type Chunk = [u8; 32];

/// Which implementation a call to [`hash_pair`] runs on this machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// `asm/ssz_hash_pair.S`, using the SHA, SSSE3 and SSE4.1 extensions.
    ShaNi,
    /// The `sha2` crate.
    Portable,
}

/// Portable implementations: the fallback, and the reference the assembly is
/// tested against.
pub mod portable {
    use super::Chunk;
    use sha2::{Digest, Sha256};

    /// Number of 32-byte chunks needed to hold `len` bytes.
    pub fn chunk_count(len: u64) -> u64 {
        (len >> 5) + u64::from(len & 31 != 0)
    }

    /// Number of levels above the leaves of a binary Merkle tree with room for
    /// `limit` leaves: 0 if `limit <= 1`, else the bit length of `limit - 1`.
    pub fn merkle_depth(limit: u64) -> u64 {
        if limit <= 1 {
            0
        } else {
            u64::from(u64::BITS - (limit - 1).leading_zeros())
        }
    }

    /// `value` as a chunk: 8 little-endian bytes, then 24 zero bytes.
    pub fn length_chunk(value: u64) -> Chunk {
        let mut chunk = [0u8; 32];
        chunk[..8].copy_from_slice(&value.to_le_bytes());
        chunk
    }

    /// SHA-256 of a 64-byte input.
    pub fn hash_64(input: &[u8; 64]) -> Chunk {
        Sha256::digest(input).into()
    }

    /// SHA-256 of `left || right`.
    pub fn hash_pair(left: &Chunk, right: &Chunk) -> Chunk {
        let mut hasher = Sha256::new();
        hasher.update(left);
        hasher.update(right);
        hasher.finalize().into()
    }
}

#[cfg(all(target_arch = "x86_64", not(feature = "force-portable")))]
mod x86_64 {
    use super::Chunk;

    // Each `asm/<name>.S` holds only labels, instructions, `.long` data and
    // comments, starting with the label `<name>:`. That text is what Lean
    // reads. The lines added here only tell the linker where the code goes and
    // what it is called; Mach-O prefixes C symbols with an underscore.
    macro_rules! asm_routine {
        ($name:literal) => {
            #[cfg(target_vendor = "apple")]
            core::arch::global_asm!(
                ".text",
                ".p2align 4",
                concat!(".globl _", $name),
                concat!("_", $name, ":"),
                include_str!(concat!("../asm/", $name, ".S")),
                options(att_syntax)
            );
            #[cfg(not(target_vendor = "apple"))]
            core::arch::global_asm!(
                ".text",
                ".p2align 4",
                concat!(".globl ", $name),
                include_str!(concat!("../asm/", $name, ".S")),
                options(att_syntax)
            );
        };
    }

    asm_routine!("ssz_chunk_count");
    asm_routine!("ssz_merkle_depth");
    asm_routine!("ssz_length_chunk");
    asm_routine!("ssz_hash_pair");

    extern "sysv64" {
        fn ssz_chunk_count(n: u64) -> u64;
        fn ssz_merkle_depth(limit: u64) -> u64;
        fn ssz_length_chunk(out: *mut u8, value: u64);
        fn ssz_hash_pair(out: *mut u8, input: *const u8);
    }

    pub fn chunk_count(len: u64) -> u64 {
        // SAFETY: a leaf routine that reads only its argument register.
        unsafe { ssz_chunk_count(len) }
    }

    pub fn merkle_depth(limit: u64) -> u64 {
        // SAFETY: a leaf routine that reads only its argument register.
        unsafe { ssz_merkle_depth(limit) }
    }

    pub fn length_chunk(value: u64) -> Chunk {
        let mut chunk = [0u8; 32];
        // SAFETY: the routine writes exactly the 32 bytes at `out`.
        unsafe { ssz_length_chunk(chunk.as_mut_ptr(), value) };
        chunk
    }

    pub fn has_sha_ni() -> bool {
        std::is_x86_feature_detected!("sha")
            && std::is_x86_feature_detected!("ssse3")
            && std::is_x86_feature_detected!("sse4.1")
    }

    /// # Safety
    /// The CPU must support SHA, SSSE3 and SSE4.1 (see [`has_sha_ni`]).
    pub unsafe fn hash_64(input: &[u8; 64]) -> Chunk {
        let mut out = [0u8; 32];
        // SAFETY: the routine reads the 64 bytes at `input`, writes the 32
        // bytes at `out`, and uses no stack; the caller vouches for the CPU.
        unsafe { ssz_hash_pair(out.as_mut_ptr(), input.as_ptr()) };
        out
    }
}

/// Number of 32-byte chunks needed to hold `len` bytes: `ceil(len / 32)`.
pub fn chunk_count(len: u64) -> u64 {
    #[cfg(all(target_arch = "x86_64", not(feature = "force-portable")))]
    return x86_64::chunk_count(len);
    #[cfg(not(all(target_arch = "x86_64", not(feature = "force-portable"))))]
    return portable::chunk_count(len);
}

/// Number of levels above the leaves of a binary Merkle tree with room for
/// `limit` leaves: 0 if `limit <= 1`, else the bit length of `limit - 1`.
pub fn merkle_depth(limit: u64) -> u64 {
    #[cfg(all(target_arch = "x86_64", not(feature = "force-portable")))]
    return x86_64::merkle_depth(limit);
    #[cfg(not(all(target_arch = "x86_64", not(feature = "force-portable"))))]
    return portable::merkle_depth(limit);
}

/// `value` as a chunk, as SSZ `mix_in_length` hashes it: 8 little-endian
/// bytes, then 24 zero bytes.
pub fn length_chunk(value: u64) -> Chunk {
    #[cfg(all(target_arch = "x86_64", not(feature = "force-portable")))]
    return x86_64::length_chunk(value);
    #[cfg(not(all(target_arch = "x86_64", not(feature = "force-portable"))))]
    return portable::length_chunk(value);
}

/// The implementation [`hash_pair`] and [`hash_64`] use on this machine.
pub fn hash_pair_backend() -> Backend {
    #[cfg(all(target_arch = "x86_64", not(feature = "force-portable")))]
    if x86_64::has_sha_ni() {
        return Backend::ShaNi;
    }
    Backend::Portable
}

/// SHA-256 of a 64-byte input (two concatenated chunks).
pub fn hash_64(input: &[u8; 64]) -> Chunk {
    #[cfg(all(target_arch = "x86_64", not(feature = "force-portable")))]
    if x86_64::has_sha_ni() {
        // SAFETY: the required CPU features were just detected.
        return unsafe { x86_64::hash_64(input) };
    }
    portable::hash_64(input)
}

/// SHA-256 of `left || right`: the node hash of SSZ merkleization.
pub fn hash_pair(left: &Chunk, right: &Chunk) -> Chunk {
    let mut input = [0u8; 64];
    input[..32].copy_from_slice(left);
    input[32..].copy_from_slice(right);
    hash_64(&input)
}
