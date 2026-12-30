//! Times serialize, deserialize and hash_tree_root of four SSZ implementations on the same
//! values:
//!
//!   ours     asm/ssz.s of this repository (x86-64 assembly, SHA-NI)
//!   bitmine  bitminetech/asm-ssz (x86-64 assembly, driven by a type descriptor)
//!   libssz   lambdaclass/libssz (Rust)
//!   ssz_rs   ralexstokes/ssz-rs (Rust)
//!
//! Before anything is timed, every implementation must give the same encoding, decode it
//! back to the same value, and give the same root.
//!
//! Usage: ssz-asm-bench [--quick]

use std::hint::black_box;
use std::time::Instant;

#[cfg_attr(not(asm), allow(dead_code))]
mod bitmine_desc;

const IMPLS: [&str; 4] = ["ours", "bitmine", "libssz", "ssz_rs"];
const OPS: [&str; 3] = ["serialize", "deserialize", "hash_tree_root"];
/// Limit of the byte list: MAX_BYTES_PER_TRANSACTION of the consensus specs.
const LIMIT: usize = 1 << 30;

struct Case {
    workload: &'static str,
    op: &'static str,
    imp: &'static str,
    /// Runs the operation the given number of times.
    run: Box<dyn FnMut(u64)>,
    samples: Vec<f64>,
}

/// What every implementation must agree on for one value.
struct Expect {
    workload: &'static str,
    enc: Vec<u8>,
    root: Option<[u8; 32]>,
}

impl Expect {
    fn new(workload: &'static str, enc: Vec<u8>) -> Self {
        Expect { workload, enc, root: None }
    }
    fn check_enc(&self, imp: &str, got: &[u8]) {
        assert!(got == &self.enc[..], "{}: {imp} gives another encoding", self.workload);
    }
    fn check_root(&mut self, imp: &str, got: [u8; 32]) {
        match self.root {
            None => self.root = Some(got),
            Some(r) => assert!(r == got, "{}: {imp} gives another root", self.workload),
        }
    }
}

macro_rules! case {
    ($cases:expr, $e:expr, $op:expr, $imp:expr, $body:expr) => {
        $cases.push(Case {
            workload: $e.workload,
            op: $op,
            imp: $imp,
            run: Box::new(move |n: u64| {
                for _ in 0..n {
                    let _ = black_box($body);
                }
            }),
            samples: Vec::new(),
        })
    };
}

// ---------------------------------------------------------------------------------- libssz

mod with_libssz {
    use super::*;
    use libssz::{SszDecode, SszEncode};
    use libssz_derive::{HashTreeRoot, SszDecode, SszEncode};
    use libssz_merkle::{HashTreeRoot, Sha2Hasher};
    pub use libssz_types::SszList;

    #[derive(Clone, Debug, PartialEq, SszEncode, SszDecode, HashTreeRoot)]
    pub struct Checkpoint {
        pub epoch: u64,
        pub root: [u8; 32],
    }

    pub fn add<T>(cases: &mut Vec<Case>, e: &mut Expect, v: T)
    where
        T: SszEncode + SszDecode + HashTreeRoot + Clone + PartialEq + 'static,
    {
        e.check_enc("libssz", &v.to_ssz());
        assert!(T::from_ssz_bytes(&e.enc).ok().as_ref() == Some(&v), "libssz decodes another value");
        e.check_root("libssz", v.hash_tree_root(&Sha2Hasher));
        {
            let v = v.clone();
            let mut buf: Vec<u8> = Vec::with_capacity(e.enc.len());
            case!(cases, e, "serialize", "libssz", {
                buf.clear();
                black_box(&v).ssz_append(&mut buf);
                buf.len()
            });
        }
        {
            let enc = e.enc.clone();
            case!(cases, e, "deserialize", "libssz", T::from_ssz_bytes(black_box(&enc)));
        }
        case!(cases, e, "hash_tree_root", "libssz", black_box(&v).hash_tree_root(&Sha2Hasher));
    }
}

// ---------------------------------------------------------------------------------- ssz_rs

mod with_ssz_rs {
    use super::*;
    pub use ssz_rs::prelude::*;

    #[derive(Clone, Debug, Default, PartialEq, Eq, SimpleSerialize)]
    pub struct Checkpoint {
        pub epoch: u64,
        pub root: [u8; 32],
    }

    pub fn add<T>(cases: &mut Vec<Case>, e: &mut Expect, v: T)
    where
        T: SimpleSerialize + Clone + PartialEq + 'static,
    {
        let mut buf = Vec::new();
        v.serialize(&mut buf).unwrap();
        e.check_enc("ssz_rs", &buf);
        assert!(T::deserialize(&e.enc).ok().as_ref() == Some(&v), "ssz_rs decodes another value");
        e.check_root("ssz_rs", v.hash_tree_root().unwrap().0);
        {
            let v = v.clone();
            let mut buf: Vec<u8> = Vec::with_capacity(e.enc.len());
            case!(cases, e, "serialize", "ssz_rs", {
                buf.clear();
                black_box(&v).serialize(&mut buf)
            });
        }
        {
            let enc = e.enc.clone();
            case!(cases, e, "deserialize", "ssz_rs", T::deserialize(black_box(&enc)));
        }
        case!(cases, e, "hash_tree_root", "ssz_rs", black_box(&v).hash_tree_root());
    }
}

// ------------------------------------------------------------------------------------ ours

#[cfg(asm)]
mod with_ours {
    use super::*;

    extern "C" {
        fn ssz_serialize_uint64(out: *mut u8, value: u64) -> usize;
        fn ssz_deserialize_uint64(out: *mut u64, input: *const u8, len: usize) -> i32;
        fn ssz_hash_tree_root_uint64(out: *mut u8, value: u64);
        fn ssz_serialize_bytes32(out: *mut u8, input: *const u8) -> usize;
        fn ssz_deserialize_bytes32(out: *mut u8, input: *const u8, len: usize) -> i32;
        fn ssz_hash_tree_root_bytes32(out: *mut u8, input: *const u8);
        fn ssz_serialize_checkpoint(out: *mut u8, input: *const u8) -> usize;
        fn ssz_deserialize_checkpoint(out: *mut u8, input: *const u8, len: usize) -> i32;
        fn ssz_hash_tree_root_checkpoint(out: *mut u8, input: *const u8);
        fn ssz_serialize_bytes(out: *mut u8, input: *const u8, n: usize) -> usize;
        fn ssz_deserialize_bytes(out: *mut u8, input: *const u8, len: usize, size: usize) -> i32;
        fn ssz_deserialize_bytelist(out: *mut u8, input: *const u8, len: usize, limit: usize) -> i32;
        fn ssz_hash_tree_root_bytes(
            out: *mut u8,
            input: *const u8,
            len: usize,
            work: *mut u8,
            count: usize,
            depth: usize,
        );
        fn ssz_mix_in_length(out: *mut u8, pair: *mut u8, length: usize);
    }

    pub fn uint64(cases: &mut Vec<Case>, e: &mut Expect, v: u64) {
        unsafe {
            let mut enc = [0u8; 8];
            assert!(ssz_serialize_uint64(enc.as_mut_ptr(), v) == 8);
            e.check_enc("ours", &enc);
            let mut back = 0u64;
            assert!(ssz_deserialize_uint64(&mut back, e.enc.as_ptr(), 8) == 0 && back == v);
            let mut root = [0u8; 32];
            ssz_hash_tree_root_uint64(root.as_mut_ptr(), v);
            e.check_root("ours", root);
        }
        let mut out = [0u8; 8];
        case!(cases, e, "serialize", "ours", unsafe {
            ssz_serialize_uint64(out.as_mut_ptr(), black_box(v))
        });
        let enc = e.enc.clone();
        let mut back = 0u64;
        case!(cases, e, "deserialize", "ours", unsafe {
            ssz_deserialize_uint64(&mut back, black_box(enc.as_ptr()), 8)
        });
        let mut root = [0u8; 32];
        case!(cases, e, "hash_tree_root", "ours", unsafe {
            ssz_hash_tree_root_uint64(root.as_mut_ptr(), black_box(v))
        });
    }

    type Ser = unsafe extern "C" fn(*mut u8, *const u8) -> usize;
    type De = unsafe extern "C" fn(*mut u8, *const u8, usize) -> i32;
    type Root = unsafe extern "C" fn(*mut u8, *const u8);

    /// A type with its own three procedures, held in memory as its encoding.
    fn fixed(cases: &mut Vec<Case>, e: &mut Expect, ser: Ser, de: De, root: Root) {
        let n = e.enc.len();
        let value = e.enc.clone();
        unsafe {
            let mut enc = vec![0u8; n];
            assert!(ser(enc.as_mut_ptr(), value.as_ptr()) == n);
            e.check_enc("ours", &enc);
            let mut back = vec![0u8; n];
            assert!(de(back.as_mut_ptr(), e.enc.as_ptr(), n) == 0 && back == value);
            let mut r = [0u8; 32];
            root(r.as_mut_ptr(), value.as_ptr());
            e.check_root("ours", r);
        }
        {
            let value = value.clone();
            let mut out = vec![0u8; n];
            case!(cases, e, "serialize", "ours", unsafe {
                ser(out.as_mut_ptr(), black_box(value.as_ptr()))
            });
        }
        {
            let enc = e.enc.clone();
            let mut out = vec![0u8; n];
            case!(cases, e, "deserialize", "ours", unsafe {
                de(out.as_mut_ptr(), black_box(enc.as_ptr()), n)
            });
        }
        let mut r = [0u8; 32];
        case!(cases, e, "hash_tree_root", "ours", unsafe {
            root(r.as_mut_ptr(), black_box(value.as_ptr()))
        });
    }

    pub fn bytes32(cases: &mut Vec<Case>, e: &mut Expect) {
        fixed(cases, e, ssz_serialize_bytes32, ssz_deserialize_bytes32, ssz_hash_tree_root_bytes32);
    }

    pub fn checkpoint(cases: &mut Vec<Case>, e: &mut Expect) {
        fixed(
            cases,
            e,
            ssz_serialize_checkpoint,
            ssz_deserialize_checkpoint,
            ssz_hash_tree_root_checkpoint,
        );
    }

    fn depth_of(chunks: usize) -> usize {
        chunks.next_power_of_two().trailing_zeros() as usize
    }

    /// ByteVector[N], N = the length of the encoding.
    pub fn byte_vector(cases: &mut Vec<Case>, e: &mut Expect) {
        let n = e.enc.len();
        let count = n.div_ceil(32);
        let depth = depth_of(count);
        let value = e.enc.clone();
        unsafe {
            let mut enc = vec![0u8; n];
            assert!(ssz_serialize_bytes(enc.as_mut_ptr(), value.as_ptr(), n) == n);
            e.check_enc("ours", &enc);
            let mut back = vec![0u8; n];
            assert!(ssz_deserialize_bytes(back.as_mut_ptr(), e.enc.as_ptr(), n, n) == 0);
            assert!(back == value);
            let mut work = vec![0u8; 64 + 32 * count + 32];
            let mut r = [0u8; 32];
            ssz_hash_tree_root_bytes(r.as_mut_ptr(), value.as_ptr(), n, work.as_mut_ptr(), count, depth);
            e.check_root("ours", r);
        }
        {
            let value = value.clone();
            let mut out = vec![0u8; n];
            case!(cases, e, "serialize", "ours", unsafe {
                ssz_serialize_bytes(out.as_mut_ptr(), black_box(value.as_ptr()), n)
            });
        }
        {
            let enc = e.enc.clone();
            let mut out = vec![0u8; n];
            case!(cases, e, "deserialize", "ours", unsafe {
                ssz_deserialize_bytes(out.as_mut_ptr(), black_box(enc.as_ptr()), black_box(n), n)
            });
        }
        let mut work = vec![0u8; 64 + 32 * count + 32];
        let mut r = [0u8; 32];
        case!(cases, e, "hash_tree_root", "ours", unsafe {
            ssz_hash_tree_root_bytes(
                r.as_mut_ptr(),
                black_box(value.as_ptr()),
                n,
                work.as_mut_ptr(),
                count,
                depth,
            )
        });
    }

    /// ByteList[limit] holding the bytes of the encoding.
    pub fn byte_list(cases: &mut Vec<Case>, e: &mut Expect, limit: usize) {
        let n = e.enc.len();
        let count = n.div_ceil(32).max(1);
        let depth = depth_of(limit.div_ceil(32));
        let value = e.enc.clone();
        // The proved contract of ssz_deserialize_bytelist asks for limit bytes at out. The
        // pages past the value are never touched.
        let mut room = vec![0u8; limit];
        unsafe {
            let mut enc = vec![0u8; n];
            assert!(ssz_serialize_bytes(enc.as_mut_ptr(), value.as_ptr(), n) == n);
            e.check_enc("ours", &enc);
            assert!(ssz_deserialize_bytelist(room.as_mut_ptr(), e.enc.as_ptr(), n, limit) == 0);
            assert!(room[..n] == value[..]);
            let mut work = vec![0u8; 64 + 32 * count + 32];
            let mut pair = [0u8; 64];
            let mut r = [0u8; 32];
            ssz_hash_tree_root_bytes(pair.as_mut_ptr(), value.as_ptr(), n, work.as_mut_ptr(), count, depth);
            ssz_mix_in_length(r.as_mut_ptr(), pair.as_mut_ptr(), n);
            e.check_root("ours", r);
        }
        {
            let value = value.clone();
            let mut out = vec![0u8; n];
            case!(cases, e, "serialize", "ours", unsafe {
                ssz_serialize_bytes(out.as_mut_ptr(), black_box(value.as_ptr()), black_box(n))
            });
        }
        {
            let enc = e.enc.clone();
            case!(cases, e, "deserialize", "ours", unsafe {
                ssz_deserialize_bytelist(room.as_mut_ptr(), black_box(enc.as_ptr()), black_box(n), limit)
            });
        }
        let mut work = vec![0u8; 64 + 32 * count + 32];
        let mut pair = [0u8; 64];
        let mut r = [0u8; 32];
        case!(cases, e, "hash_tree_root", "ours", unsafe {
            ssz_hash_tree_root_bytes(
                pair.as_mut_ptr(),
                black_box(value.as_ptr()),
                black_box(n),
                work.as_mut_ptr(),
                count,
                depth,
            );
            ssz_mix_in_length(r.as_mut_ptr(), pair.as_mut_ptr(), n)
        });
    }
}

// --------------------------------------------------------------------------------- bitmine

#[cfg(asm)]
mod with_bitmine {
    use super::*;

    extern "C" {
        fn bm_ssz_serialize(ty: *const u64, value: *const u64, scratch: *mut u64, out: *mut u64) -> u64;
        fn bm_ssz_deserialize(ty: *const u64, ser: *const u64, scratch: *mut u64, value: *mut u64) -> u64;
        fn bm_ssz_hash_tree_root(ty: *const u64, value: *const u64, scratch: *mut u64, root: *mut u64) -> u64;
    }

    /// A buffer that starts with the 24 byte header {size, offset = 24, count} and then holds
    /// the bytes: the layout of a `ByteList`, and of a byte list `Value`.
    fn with_header(bytes: &[u8]) -> Vec<u64> {
        let words = 3 + bytes.len().div_ceil(8);
        let mut v = vec![0u64; words];
        v[0] = 8 * words as u64;
        v[1] = 24;
        v[2] = bytes.len() as u64;
        bytes_mut(&mut v)[24..24 + bytes.len()].copy_from_slice(bytes);
        v
    }

    fn bytes_of(v: &[u64]) -> &[u8] {
        unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, 8 * v.len()) }
    }

    fn bytes_mut(v: &mut [u64]) -> &mut [u8] {
        unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, 8 * v.len()) }
    }

    fn scratch_for(desc: &[u64]) -> Vec<u64> {
        // The root node's `scratch` field (offset 64 of the node) is what every call needs.
        let root_node = (desc[1] / 8 + 9 * desc[5]) as usize;
        let size = desc[root_node + 8] as usize;
        let mut s = vec![0u64; size.div_ceil(8)];
        s[0] = 8 * s.len() as u64;
        s
    }

    /// `mem` is the value as Bitmine holds it in memory. For the types here that is the
    /// encoding, with the 24 byte header in front when the type is a byte list.
    pub fn add(cases: &mut Vec<Case>, e: &mut Expect, desc: &'static [u64], variable: bool) {
        let n = e.enc.len();
        let value: Vec<u64> = if variable {
            with_header(&e.enc)
        } else {
            let mut v = vec![0u64; n.div_ceil(8)];
            bytes_mut(&mut v)[..n].copy_from_slice(&e.enc);
            v
        };
        let ser_in = with_header(&e.enc);
        let empty_out = |filled: &Vec<u64>| {
            let mut v = vec![0u64; filled.len()];
            v[0] = 8 * filled.len() as u64;
            v
        };
        unsafe {
            let mut scratch = scratch_for(desc);
            let mut out = empty_out(&ser_in);
            assert!(bm_ssz_serialize(desc.as_ptr(), value.as_ptr(), scratch.as_mut_ptr(), out.as_mut_ptr()) == 0);
            assert!(out[1] == 24 && out[2] == n as u64);
            e.check_enc("bitmine", &bytes_of(&out)[24..24 + n]);
            let mut back = empty_out(&value);
            assert!(bm_ssz_deserialize(desc.as_ptr(), ser_in.as_ptr(), scratch.as_mut_ptr(), back.as_mut_ptr()) == 0);
            let skip = if variable { 8 } else { 0 };
            let used = if variable { 24 + n } else { n };
            assert!(bytes_of(&back)[skip..used] == bytes_of(&value)[skip..used], "bitmine decodes another value");
            let mut root = [0u64; 4];
            assert!(bm_ssz_hash_tree_root(desc.as_ptr(), value.as_ptr(), scratch.as_mut_ptr(), root.as_mut_ptr()) == 0);
            e.check_root("bitmine", bytes_of(&root).try_into().unwrap());
        }
        {
            let value = value.clone();
            let mut scratch = scratch_for(desc);
            let mut out = empty_out(&ser_in);
            case!(cases, e, "serialize", "bitmine", unsafe {
                bm_ssz_serialize(desc.as_ptr(), black_box(value.as_ptr()), scratch.as_mut_ptr(), out.as_mut_ptr())
            });
        }
        {
            let mut scratch = scratch_for(desc);
            let mut back = empty_out(&value);
            case!(cases, e, "deserialize", "bitmine", unsafe {
                bm_ssz_deserialize(desc.as_ptr(), black_box(ser_in.as_ptr()), scratch.as_mut_ptr(), back.as_mut_ptr())
            });
        }
        let mut scratch = scratch_for(desc);
        let mut root = [0u64; 4];
        case!(cases, e, "hash_tree_root", "bitmine", unsafe {
            bm_ssz_hash_tree_root(desc.as_ptr(), black_box(value.as_ptr()), scratch.as_mut_ptr(), root.as_mut_ptr())
        });
    }
}

// ------------------------------------------------------------------------------- workloads

/// Deterministic bytes (xorshift64*).
fn bytes(seed: u64, n: usize) -> Vec<u8> {
    let mut x = seed | 1;
    (0..n)
        .map(|_| {
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            (x.wrapping_mul(0x2545F4914F6CDD1D) >> 56) as u8
        })
        .collect()
}

const WORKLOADS: [&str; 6] = [
    "uint64",
    "Bytes32",
    "Checkpoint",
    "ByteVector[96]",
    "ByteVector[4096]",
    "ByteList[2^30], 1024 bytes",
];

fn build() -> Vec<Case> {
    let mut cases = Vec::new();
    let c = &mut cases;

    {
        let v = 0x0123_4567_89ab_cdefu64;
        let e = &mut Expect::new(WORKLOADS[0], v.to_le_bytes().to_vec());
        #[cfg(asm)]
        {
            with_ours::uint64(c, e, v);
            with_bitmine::add(c, e, &bitmine_desc::U64, false);
        }
        with_libssz::add(c, e, v);
        with_ssz_rs::add(c, e, v);
    }
    {
        let v: [u8; 32] = bytes(1, 32).try_into().unwrap();
        let e = &mut Expect::new(WORKLOADS[1], v.to_vec());
        #[cfg(asm)]
        {
            with_ours::bytes32(c, e);
            with_bitmine::add(c, e, &bitmine_desc::BYTES32, false);
        }
        with_libssz::add(c, e, v);
        with_ssz_rs::add(c, e, v);
    }
    {
        let epoch = 0x0000_0000_0005_f3a1u64;
        let root: [u8; 32] = bytes(2, 32).try_into().unwrap();
        let mut enc = epoch.to_le_bytes().to_vec();
        enc.extend_from_slice(&root);
        let e = &mut Expect::new(WORKLOADS[2], enc);
        #[cfg(asm)]
        {
            with_ours::checkpoint(c, e);
            with_bitmine::add(c, e, &bitmine_desc::CHECKPOINT, false);
        }
        with_libssz::add(c, e, with_libssz::Checkpoint { epoch, root });
        with_ssz_rs::add(c, e, with_ssz_rs::Checkpoint { epoch, root });
    }
    {
        let v: [u8; 96] = bytes(3, 96).try_into().unwrap();
        let e = &mut Expect::new(WORKLOADS[3], v.to_vec());
        #[cfg(asm)]
        {
            with_ours::byte_vector(c, e);
            with_bitmine::add(c, e, &bitmine_desc::BYTES96, false);
        }
        with_libssz::add(c, e, v);
        with_ssz_rs::add(c, e, with_ssz_rs::Vector::<u8, 96>::try_from(v.to_vec()).unwrap());
    }
    {
        let v: [u8; 4096] = bytes(4, 4096).try_into().unwrap();
        let e = &mut Expect::new(WORKLOADS[4], v.to_vec());
        #[cfg(asm)]
        {
            with_ours::byte_vector(c, e);
            with_bitmine::add(c, e, &bitmine_desc::BYTES4096, false);
        }
        with_libssz::add(c, e, v);
        with_ssz_rs::add(c, e, with_ssz_rs::Vector::<u8, 4096>::try_from(v.to_vec()).unwrap());
    }
    {
        let v = bytes(5, 1024);
        let e = &mut Expect::new(WORKLOADS[5], v.clone());
        #[cfg(asm)]
        {
            with_ours::byte_list(c, e, LIMIT);
            with_bitmine::add(c, e, &bitmine_desc::BYTELIST_2P30, true);
        }
        with_libssz::add(c, e, with_libssz::SszList::<u8, LIMIT>::try_from(v.clone()).unwrap());
        with_ssz_rs::add(c, e, with_ssz_rs::List::<u8, LIMIT>::try_from(v).unwrap());
    }
    cases
}

// ---------------------------------------------------------------------------------- timing

fn time(case: &mut Case, calls: u64) -> f64 {
    let t = Instant::now();
    (case.run)(calls);
    t.elapsed().as_nanos() as f64
}

fn percentile(sorted: &[f64], p: f64) -> f64 {
    sorted[((sorted.len() - 1) as f64 * p).round() as usize]
}

fn cpu() -> String {
    let name = std::fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split(':').nth(1))
                .map(|n| n.trim().to_string())
        })
        .unwrap_or_else(|| "unknown".to_string());
    #[cfg(target_arch = "x86_64")]
    let features = {
        let mut f = Vec::new();
        if is_x86_feature_detected!("sha") {
            f.push("sha");
        }
        if is_x86_feature_detected!("avx2") {
            f.push("avx2");
        }
        if is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw") {
            f.push("avx512");
        }
        f.join(" ")
    };
    #[cfg(not(target_arch = "x86_64"))]
    let features = String::new();
    format!("{name} [{features}]")
}

fn show(ns: f64) -> String {
    if ns < 10.0 {
        format!("{ns:.2} ns")
    } else if ns < 1000.0 {
        format!("{ns:.1} ns")
    } else if ns < 1_000_000.0 {
        format!("{:.2} µs", ns / 1e3)
    } else {
        format!("{:.2} ms", ns / 1e6)
    }
}

fn main() {
    let quick = std::env::args().any(|a| a == "--quick");
    let (sample_ns, rounds, per_round) = if quick { (2e5, 1, 3) } else { (5e6, 5, 7) };

    let mut cases = build();
    println!("every implementation agrees on {} values", WORKLOADS.len());
    println!("cpu: {}", cpu());
    println!("arch: {}, asm libraries: {}", std::env::consts::ARCH, cfg!(asm));
    println!("samples: {} of about {} ms each{}", rounds * per_round, sample_ns / 1e6, if quick { " (quick: not a measurement)" } else { "" });

    // How many calls fill one sample.
    let mut calls = Vec::new();
    for case in cases.iter_mut() {
        let mut n = 1u64;
        loop {
            let t = time(case, n);
            if t >= sample_ns / 4.0 || n >= 1 << 40 {
                calls.push(((n as f64 * sample_ns / t.max(1.0)).ceil() as u64).max(1));
                break;
            }
            n *= 4;
        }
    }
    // A round times every case, so drift between rounds shows in the spread.
    for _ in 0..rounds {
        for (case, &n) in cases.iter_mut().zip(&calls) {
            for _ in 0..per_round {
                let t = time(case, n);
                case.samples.push(t / n as f64);
            }
        }
    }
    for case in cases.iter_mut() {
        case.samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    }

    println!();
    println!("workload\top\timpl\tp25_ns\tmedian_ns\tp75_ns");
    for case in &cases {
        println!(
            "{}\t{}\t{}\t{:.3}\t{:.3}\t{:.3}",
            case.workload,
            case.op,
            case.imp,
            percentile(&case.samples, 0.25),
            percentile(&case.samples, 0.5),
            percentile(&case.samples, 0.75)
        );
    }

    for op in OPS {
        println!();
        println!("### {op} (median time of one call)");
        println!();
        println!("| value | {} |", IMPLS.join(" | "));
        println!("|---|{}", "---:|".repeat(IMPLS.len()));
        for w in WORKLOADS {
            let cells: Vec<String> = IMPLS
                .iter()
                .map(|imp| {
                    cases
                        .iter()
                        .find(|c| c.workload == w && c.op == op && c.imp == *imp)
                        .map(|c| show(percentile(&c.samples, 0.5)))
                        .unwrap_or_else(|| "–".to_string())
                })
                .collect();
            println!("| {w} | {} |", cells.join(" | "));
        }
    }
}
