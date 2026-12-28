# Notes for agents

Ogma is a small language with a compiler, a portable bytecode format and a virtual machine, in Rust. `docs/architecture.md` describes the current design and its limits; keep it in step with the code in the same commit.

- Before a pull request: `cargo check --workspace --all-targets`, `cargo test --workspace`, and the tests again with `--release`. Name `--workspace`: without it only two of the crates are tested. CI treats warnings as errors and runs on Linux, Windows and macOS, and on Rust 1.85, the oldest version supported.
- `unsafe` is forbidden in the whole workspace.
- Bytecode is untrusted input: the verifier and the decoder refuse what is malformed, with an error and never a panic. A new instruction needs the verifier, the codec, the optimizer and the runtime, and cases in `crates/ogma/tests/resilience.rs`.
- Optimized and unoptimized programs must behave the same, faults included.
- The bytecode format is the stable interface: a change to it that old files do not survive needs a new format version.
- Everything in this repository is in English. Ogma is not a sandbox for hostile code; do not describe it as one.
