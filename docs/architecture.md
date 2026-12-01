# Architecture

Ogma is a statically typed, expression-oriented language with a verified stack-bytecode runtime that can be embedded in Rust programs. This document describes the current design, its resource model and its limits. The surface language is described in [language.md](language.md).

## Workspace

| Crate | Package | Role |
| --- | --- | --- |
| `crates/diagnostics` | `ogma-diagnostics` | Source spans and structured diagnostics |
| `crates/syntax` | `ogma-syntax` | Lexer, AST and parser |
| `crates/bytecode` | `ogma-bytecode` | Instruction set, verifier, control-flow graph, codec, static linker, source maps, text backend |
| `crates/compiler` | `ogma-compiler` | AST validation, semantic checks and bytecode generation |
| `crates/optimizer` | `ogma-optimizer` | Verified bytecode transformations and analyses |
| `crates/runtime` | `ogma-runtime` | Virtual machine, sessions and host capabilities |
| `crates/ogma` | `ogma` | Public facade and source-module loading |
| `crates/cli` | `ogma-cli` | Command-line adapter; builds the `ogma` executable |

Dependencies point one way: diagnostics ← syntax ← bytecode ← compiler / optimizer / runtime ← facade ← CLI. The runtime never calls the compiler. Backends consume a verified `Program`, and other frontends can produce a `Program` without the default parser.

All crates forbid `unsafe` code. Public APIs return `Result` values instead of panicking on invalid input. The facade and CLI bound all host input; the lower-level crate APIs are meant for trusted integrations that apply their own input policy. Packages have no release numbers and are not published.

## Design decisions

- Single-threaded stack VM with in-memory instructions and a versioned portable binary format.
- ASCII identifiers; explicit static scalar types; immutable UTF-8 strings and immutable homogeneous arrays.
- Mixed integer/float arithmetic promotes to float and may lose precision; mixed integer/float comparisons are exact.
- Module-scope functions without closures; no module globals, initialization code, package versions or dynamic loading.
- No native FFI. Typed host capabilities are the only way to call native code, and the host registers them explicitly.
- Logical resource budgets (fuel, work, bytes, slots, stack) instead of a process memory or CPU quota. Process isolation is provided separately by the CLI.

There is no native or JIT backend; one would need its own design and benchmarks.

## Syntax

The lexer and parser work on source units of at most 1 MiB (`MAX_SOURCE_BYTES`). The lexer rejects oversized input before scanning. The public token parser also accepts caller-supplied tokens, so it checks token count, total identifier and string bytes, identifier syntax, floating literals, string lengths and span ordering before it builds an AST. Overlapping or nonmonotone spans are rejected; zero-width synthesized separators and EOF are allowed.

Expression-tree depth is checked while the AST is built, so long chains cannot bypass the parser's recursion and chain limits. Negating a caller-supplied minimum signed integer in a pattern returns a diagnostic.

## Compiler

Before generating code, the compiler validates the public AST with an iterative traversal, because callers can construct or modify AST nodes directly. The check covers:

- statement and expression depth (128 each) and total nodes (one million), including parameter records and match patterns;
- identifier and string text against a 16 MiB logical AST-text budget, each identifier against the source-unit limit and ASCII identifier syntax;
- qualified names only for function, host declaration and call names, with the final qualified name checked against the bytecode name limits;
- spans, scalar literals, parameter and argument counts, duplicate parameter names, array sizes and match arm counts.

Rejected trees never reach the recursive code generator. The compiler protects compilation, not the destruction of an arbitrarily deep tree that the caller owns. Single-statement control bodies built directly as ASTs get their own lexical scope, like source blocks.

Code generation:

- Each declared function has one shared, immutable signature. External declarations share one `HostSignature` across all call sites, and signature validity is checked at declaration, including for unused declarations.
- Local slots are reused when a lexical scope or an internal temporary ends. Reuse requires exactly the same static type. Parameters and live outer bindings stay pinned; range and match temporaries are released after their last generated use. Released slots are sorted before reuse, so output is deterministic.
- `for` ranges use two local slots and checked integer loop control and evaluate their bounds once. Loop exits and continues use a nested fixup stack.
- Conditional expressions lower to the same typed branch/join code as short-circuit boolean operators. Function tail expressions and expression bodies lower to ordinary returns.
- Matches store the subject in an internal slot, check exhaustiveness and duplicates first, and emit typed equality branches. Integer matches with eight or more literal arms use a balanced signed-comparison tree with a shared wildcard target (O(log n) comparisons). String, char and bool matches use linear dispatch. Arms are compiled in source order.

`compile_with_limits` applies the caller's `VerifyLimits` during emission. An instruction budget is shared across the entry and all function bodies, every instruction insertion is fallible, and new slots are checked before allocation. Logical string and host-signature byte budgets are shared across bodies, using the same constants as the verifier. The facade exposes `compile_with_limits` and `compile_named_with_limits`; the module loader exposes `compile_with_sources_and_limits`.

## Bytecode

### Program

A verified `Program` holds immutable bodies in shared `Arc` storage, so cloning a program does not copy instructions. Verification records the total instruction count, the largest per-body slot count and the largest reachable operand depth, so later checks against other `VerifyLimits` take constant time. Each program also has a lazy, thread-safe per-body dependency index, used by closure and preflight queries and bounded by the verified body and instruction counts.

### Verifier

The verifier first checks body metadata and every instruction structurally, including unreachable code, and then runs a typed dataflow analysis over the reachable basic blocks:

- operand stack types must be identical at joins;
- definite initialization of locals is a packed bitmap intersected across incoming edges (64 locals per word);
- each body has one static local type table, and conflicting types are rejected;
- call and return signatures and host-call descriptors are checked.

All of this shares one bounded work allowance per module, covering metadata, structural scans, host signature bytes, CFG construction, block tables and dataflow. Aggregate body and instruction counts are checked before any instruction is scanned. Type-state memory is limited to 8 Mi logical cells per body and work to 64 Mi logical units per module; the temporary operand stack inside a block is also bounded. State tables, worklists and state copies use fallible reservation. `Program::module_with_remaining` lets an embedder share one allowance across several modules. The runtime keeps its own checks as defense in depth.

### Control-flow graph

`bytecode::cfg` provides the shared basic-block graph used by the verifier and optimizer:

- leader discovery, successor edges and reachability (`Graph::build_with_remaining`, `reachable_with_remaining`), capped at one million blocks and sixteen million work units;
- reachable reverse postorder and immediate dominators by iterative fixed-point intersection, with O(1) dominance queries;
- dominance frontiers and iterated frontiers for definition sets (`iterated_with_remaining`).

Every entry point charges index and table sizes before allocating, and fails with a diagnostic instead of returning a partial result.

### Values and instructions

Scalar types are `int`, `float`, `bool`, `char` and `string`. Floats must be finite. Strings are immutable `Arc<str>` values of at most 64 KiB; program string constants are limited to 8 MiB in total.

Arrays are immutable and homogeneous, with exact element types and rank at most eight. Elements are scalars or arrays of exactly one type. Because rank strictly decreases from parent to child, arrays cannot form cycles and destruction depth is bounded. Each backing array holds at most 1024 entries; logical expansion is capped at 1,048,576 entries and 64 MiB of string bytes. Array construction validates each element once and caches the logical cost, so repeated references are charged without walking the shared tree. Array type codes are `rank * 16 + scalar code`. `MakeArray` builds arrays (constants cannot push arrays directly), `Index` takes an `int` and checks bounds, and `Length` returns `int`.

`bytecode::eval` is the scalar evaluator shared by the runtime and the optimizer. It rejects non-finite operands, oversized strings and array equality, and its result types match the static operator table.

### Binary format

Artifacts start with an 8-byte magic that carries the format variant:

| Magic | Nested arrays | Source map |
| --- | --- | --- |
| `OGMBC\x04\0\0` | no | no |
| `OGMBC\x05\0\0` | no | yes |
| `OGMBC\x06\0\0` | yes | no |
| `OGMBC\x07\0\0` | yes | yes |

The encoder writes the smallest variant the program needs; the decoder accepts all four and rejects anything else.

The magic is followed by a little-endian `u32` body count. Each body has a length-prefixed UTF-8 name, parameter types, an optional return type, slot and instruction counts, then 17-byte instruction headers (`u8` opcode, `u64` operand, `u32` span start and end). Some opcodes carry trailing data:

- opcode 18 (string constant): UTF-8 bytes; the operand holds the length;
- opcode 19 (array of scalars): scalar type code in the high 32 bits, element count in the low 32 bits;
- opcode 22 (host call): name length in the low 32 bits and parameter count in the high 32 bits, followed by the name, parameter type codes and result code;
- opcode 23 (nested array): immediate array type in the high 32 bits, element count in the low 32 bits.

Mapped variants append a `u32` file count and, per file, the name, source byte length, line count and line starts. Source text is not embedded.

Decoding checks every length and limit before allocating, rejects invalid body metadata before reserving instruction storage, interns repeated string constants and host signatures (up to 4,096 distinct entries each, while still charging every occurrence), and runs the full verifier. Re-encoding a decoded program is byte-identical. `decode_with_remaining` charges the encoded length and verification against a caller-owned allowance. Artifacts are not signed or authenticated, and loading one grants no native capabilities.

### Source maps

Linked source units occupy disjoint global byte ranges. `SourceMap` resolves a global span to its file, local span, line and UTF-8 byte column. File names and line tables are shared and copy-on-write, so relocation and cloning do not copy line arrays. `covers` checks span coverage separately from line lookup. `Program::with_source_map_with_remaining` charges the span scan before running it; attaching the same immutable map again costs nothing. The CLI stores logical file names, not absolute paths. Source maps are descriptive metadata, not authenticated provenance.

### Static linking

`bytecode::link` links independently verified artifacts:

- `link` binds host capability names globally to library functions; `link_scoped` with `ScopedBinding` and `Importer::{Entry, Library(index)}` binds them per importing module, so the same import name can resolve differently in different inputs;
- library entry bodies are omitted, internal calls relocated and exact signatures checked; unused or duplicate bindings are rejected, and unbound imports stay host capabilities;
- all retained bodies are planned before any instruction is copied: names, slots, relocated spans, signatures, string and host-signature budgets and source-map sizes;
- source maps are concatenated with checked offsets; mixing mapped and unmapped inputs is rejected;
- the result is verified again; `link_with_remaining` and `link_scoped_with_remaining` share one allowance across planning and verification.

`link::reachability` computes a conservative dependency closure from the entry (and optional exported roots) and a deterministic manifest of external capabilities. `link::retain` removes unreferenced bodies, remaps call IDs, returns the ID map and reverifies. Retention is opt-in, because directly invoked functions may be otherwise unreferenced. The manifest describes requirements; it does not authorize them.

## Optimizer

Every pass implements `Pass` and returns a verified program. `optimize` runs arbitrary passes and enforces the caller's limits after each one. Analyses have explicit work and storage limits; an optional pass that runs out of budget keeps the original verified body. A pass that changes nothing returns the original shared storage.

Default pipeline (`optimize_default`, CLI `build-opt`):

- `ConstantFold`: bounded forward must-constant propagation over the CFG (exact agreement at joins, including float bit patterns), followed by scalar folding;
- `ControlFlowSimplify`: folds known boolean branches, threads acyclic jump chains and removes unreachable code.

Compact pipeline (`optimize_compact`, CLI `build-compact`) adds:

- `DeadStores`: backward liveness; dead stores become `Pop`, keeping operand evaluation, and unreferenced slots are compacted;
- `DiscardPure`: removes `Push`/`Load` + `Pop` pairs inside a block and jumps to the next instruction;
- `SlotPacking`: reuses slots across non-overlapping live intervals of the same type, with parameters pinned.

The compact pipeline verifies intermediate results against a ceiling at least as large as the input's verified facts and applies the requested limits to the final result.

Opt-in analyses and passes:

- `ConstantPropagation`: the dense propagation step on its own;
- `local_ssa`: pruned local-slot SSA with typed versions and phi nodes;
- `stack_ssa`: typed def-use form for operand-stack values with block arguments, linked to local SSA;
- `SsaConstants`: sparse constant propagation over SSA;
- `SsaConditionalConstants`: sparse conditional constant propagation with executable-edge tracking.

Passes never remove faulting arithmetic, indexing, array construction, calls or output, and failing operations keep their source spans. Optimization can change instruction counts, fuel use and physical resource use. The SSA forms are analyses; there is no SSA lowering or native code generation.

## Runtime

### Sessions

`vm::Session` owns the instruction position, call frames, a contiguous local-slot arena and all resource counters; it borrows the program, the host and the output sink. The one-shot functions (`execute`, `execute_to`, `execute_with_host`) use the same engine.

- `run_slice(n)` runs at most `n` instructions and then pauses. Fuel and all other budgets are cumulative across slices.
- Completion and failure are terminal, so host effects are never replayed. A paused or unstarted session can be cancelled; cancellation keeps metrics and delivered effects and releases VM memory.
- If trusted host or sink code panics and the embedder catches the unwind, the next slice reports a terminal diagnostic instead of resuming partially updated state. The runtime does not catch panics itself.
- `Session::with_tail_calls` enables proper tail calls for a `Call` directly followed by `Return` with a matching result type. Ordinary recursion still counts against the call-depth limit.
- `Session::invoke` and `vm::invoke_with_host` call one verified function by body ID with typed arguments and return a typed value; module entry is skipped and arguments are charged to the data budgets.
- Metrics report instructions, calls, tail calls, output and peak logical resource use.

### Resource model

Limits are logical and checked in the VM:

- fuel counts executed instructions;
- work is charged in proportion to expensive operations: string processing, array construction, local-slot initialization and retirement, host arguments and results;
- operand stack growth is measured across all active frames, not from static per-body maxima;
- slots, call depth, string allocation bytes, array allocation elements, output values, output bytes, output array elements and host calls each have their own limit (`vm::Limits`).

Slot, operand and frame storage is reserved fallibly before ownership changes or host calls. Calls reserve space for their result before entering code that may have side effects. These limits do not bound wall-clock time or allocator behavior, and they do not cover work done inside host callbacks.

### Output and host capabilities

Output goes through a fallible, budgeted `OutputSink`; `execute_to` accepts a custom sink.

Source `extern fn` declarations compile to `HostCall` instructions with a name, parameter types and a result type. `vm::host::Registry` maps names to typed Rust callbacks. Default execution, including every CLI command, denies all host calls.

- The registry matches the full signature before calling a callback and validates argument and result values (types, finite floats, string limits) itself as well.
- `Registry::prepare` and `prepare_function` check every capability reachable from the entry or from one function before any instruction runs, and report a missing or mismatched capability with its call-site span.
- Host-call arguments are charged to the work budget before the callback runs; results are charged to the data budgets.

Host callbacks are trusted code. The VM cannot isolate them, bound their CPU or memory use, or roll back their side effects.

## Source modules

`import math` loads `math.ogm` through a `modules::ModuleResolver`; the library itself performs no I/O. Modules are linked statically at the AST level into one verified program:

- direct imports only; libraries contain imports and functions, and all functions are exported;
- traversal is bounded and detects cycles; depth is measured along the longest import path, including cached dependencies;
- entry and imported units share one `AstBudget`, charged before each unit is retained, including the bytes added by qualification;
- missing imports, undeclared qualified calls and duplicate names are rejected.

`modules::compile_with_sources` returns the program and its source map. Compiler and linker diagnostics are annotated automatically; runtime diagnostics can be annotated with the same map.

## Command-line interface

```text
ogma check|emit FILE
ogma run FILE [fuel]
ogma build|build-opt|build-compact FILE OUTPUT
ogma exec ARTIFACT [fuel]
ogma exec-isolated|exec-limited ARTIFACT [timeout-ms]
ogma link ENTRY OUTPUT [--library NAME FILE]... [--bind IMPORT NAME FUNCTION | --bind-from FROM IMPORT NAME FUNCTION]...
```

`-` reads from stdin; stdin sources do not resolve imports. Fuel defaults to 1,000,000.

- Arguments are parsed into a typed invocation before any file or stdin is opened. Non-UTF-8 arguments are rejected, and writes to stdout and stderr are fallible.
- Source paths are canonicalized before reading, and the import root comes from the same resolved path. The directory resolver rejects modules that resolve outside that root. This keeps paths consistent; it is not a race-free sandbox in a directory that others can write to concurrently.
- `build`, `build-opt`, `build-compact` and `link` write a synced staging file next to the destination and publish it with a no-clobber hard link. Existing files and symlinks are never replaced. Filesystems without hard links return an error.
- `exec-isolated` runs a host-free artifact in a child process of the same executable: the artifact goes over stdin, the environment is cleared, stdout and stderr are captured with 16 MiB and 64 KiB caps, and the worker is killed after the timeout (1 to 60,000 ms, default 5,000). Output is published only on success.
- `exec-limited` is Linux-only. It starts the same worker through `/usr/bin/prlimit` with 512 MiB address space, 5 s CPU, no core or regular-file output and 64 file descriptors. It fails on other platforms instead of falling back.
- `link` accepts at most 128 libraries and 64 MiB of input, and shares a 256 Mi-unit work allowance across decoding and linking. Names and bindings are checked before any file is opened. Global `--bind` and scoped `--bind-from` cannot be mixed; `FROM` is a library name or `@entry`.

Process isolation limits failures and wall-clock time. It does not prevent filesystem or network access.

## Verification

Unit and integration tests cover each crate. `crates/ogma/tests/resilience.rs` adds deterministic generated cases: typed expression combinations, checked arithmetic faults, equivalence of unoptimized, default and compact execution, source-span preservation, canonical codec roundtrips, truncated and mutated bytecode and malformed Unicode. These complement targeted tests and are not a substitute for long-running coverage-guided fuzzing.

`cargo run --release -p ogma --example perf` runs a fixed workload and reports elapsed time, executed instructions and artifact size. Timings are informational and not a CI gate.

GitHub Actions (`.github/workflows/rust-verification.yml`) runs on Linux, macOS and Windows with latest stable Rust: a warnings-denied check, debug and release tests, the CLI examples and the perf example. A separate Linux job checks and tests on Rust 1.85, the minimum supported version.

## Limits

- Not a security sandbox for hostile multi-tenant code; use process isolation and external memory and CPU limits.
- Logical budgets do not bound wall-clock time, allocator overhead or host callbacks. Reservation failures that Rust reports are handled; allocator aborts are not.
- No closures, generics, mutable collections, module globals or cyclic data.
- No native FFI, dynamic loading, JIT or native code generation.
- Native ABI compatibility is not promised; the portable bytecode format is the stable interface.
- CLI paths and arguments must be UTF-8.
