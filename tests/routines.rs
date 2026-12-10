//! Known answers, and differential tests of the dispatching functions against
//! `ssz_asm::portable`. On x86-64 the dispatching functions run the assembly.

use ssz_asm::{portable, Backend, Chunk};

/// Deterministic test inputs (xorshift64*), so failures reproduce.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn chunk(&mut self) -> Chunk {
        let mut chunk = [0u8; 32];
        for word in chunk.chunks_mut(8) {
            word.copy_from_slice(&self.next().to_le_bytes());
        }
        chunk
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Values around every power of two, plus random ones.
fn interesting_u64s() -> Vec<u64> {
    let mut values = vec![0, 1, 2, 3, 31, 32, 33, 63, 64, 65, u64::MAX - 1, u64::MAX];
    for shift in 0..64 {
        let power = 1u64 << shift;
        values.extend([power.wrapping_sub(1), power, power.wrapping_add(1)]);
    }
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    values.extend((0..10_000).map(|_| rng.next()));
    values
}

#[test]
fn chunk_count_known_answers() {
    for (len, expected) in [(0, 0), (1, 1), (31, 1), (32, 1), (33, 2), (64, 2), (65, 3)] {
        assert_eq!(ssz_asm::chunk_count(len), expected, "len {len}");
    }
    assert_eq!(ssz_asm::chunk_count(u64::MAX), 1 << 59);
}

#[test]
fn chunk_count_matches_portable() {
    for len in interesting_u64s() {
        assert_eq!(ssz_asm::chunk_count(len), portable::chunk_count(len), "len {len}");
    }
}

#[test]
fn merkle_depth_known_answers() {
    for (limit, expected) in
        [(0, 0), (1, 0), (2, 1), (3, 2), (4, 2), (5, 3), (8, 3), (9, 4), (1 << 40, 40)]
    {
        assert_eq!(ssz_asm::merkle_depth(limit), expected, "limit {limit}");
    }
    assert_eq!(ssz_asm::merkle_depth(u64::MAX), 64);
}

#[test]
fn merkle_depth_matches_portable() {
    for limit in interesting_u64s() {
        assert_eq!(ssz_asm::merkle_depth(limit), portable::merkle_depth(limit), "limit {limit}");
    }
}

#[test]
fn length_chunk_known_answer() {
    let mut expected = [0u8; 32];
    expected[..8].copy_from_slice(&[8, 7, 6, 5, 4, 3, 2, 1]);
    assert_eq!(ssz_asm::length_chunk(0x0102_0304_0506_0708), expected);
}

#[test]
fn length_chunk_matches_portable() {
    for value in interesting_u64s() {
        assert_eq!(ssz_asm::length_chunk(value), portable::length_chunk(value), "value {value}");
    }
}

#[test]
fn hash_pair_known_answers() {
    // Printed so that a CI log shows whether the assembly actually ran.
    println!("hash_pair backend: {:?}", ssz_asm::hash_pair_backend());
    if cfg!(not(target_arch = "x86_64")) || cfg!(feature = "force-portable") {
        assert_eq!(ssz_asm::hash_pair_backend(), Backend::Portable);
    }

    // SHA-256 of 64 zero bytes: the SSZ zero hash of depth 1.
    let zero = [0u8; 32];
    assert_eq!(
        hex(&ssz_asm::hash_pair(&zero, &zero)),
        "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b"
    );
    // SHA-256 of the bytes 0, 1, ..., 63.
    let mut input = [0u8; 64];
    for (i, byte) in input.iter_mut().enumerate() {
        *byte = i as u8;
    }
    assert_eq!(
        hex(&ssz_asm::hash_64(&input)),
        "fdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108"
    );
}

#[test]
fn hash_pair_matches_portable() {
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    for _ in 0..10_000 {
        let (left, right) = (rng.chunk(), rng.chunk());
        assert_eq!(ssz_asm::hash_pair(&left, &right), portable::hash_pair(&left, &right));
    }
}

#[test]
fn zero_hashes_chain() {
    // Thirty-two levels of the zero-subtree table, each feeding the next.
    let (mut ours, mut reference) = ([0u8; 32], [0u8; 32]);
    for _ in 0..32 {
        ours = ssz_asm::hash_pair(&ours, &ours);
        reference = portable::hash_pair(&reference, &reference);
        assert_eq!(ours, reference);
    }
}
