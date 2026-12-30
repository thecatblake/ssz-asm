// Links the two assembly libraries when SSZ_BENCH_NATIVE names the directory that
// native.sh filled. Without it the bench times only the two Rust libraries.
fn main() {
    println!("cargo::rustc-check-cfg=cfg(asm)");
    println!("cargo::rerun-if-env-changed=SSZ_BENCH_NATIVE");
    if let Ok(dir) = std::env::var("SSZ_BENCH_NATIVE") {
        println!("cargo::rerun-if-changed={dir}/libsszasm_ours.a");
        println!("cargo::rerun-if-changed={dir}/libsszasm_bitmine.a");
        println!("cargo::rustc-link-search=native={dir}");
        println!("cargo::rustc-link-lib=static=sszasm_ours");
        println!("cargo::rustc-link-lib=static=sszasm_bitmine");
        println!("cargo::rustc-cfg=asm");
    }
}
