# Ogma
A Rust-first embeddable language infrastructure, with a statically typed, expression-oriented language design.

## Build
Rust 1.85 is the declared minimum toolchain. The Rust implementation replaces the legacy Go project retained in Git history; it is not a compatibility layer.
```sh
cargo test --workspace
cargo run -p ogma-cli -- run examples/demo.ogm
cargo run -p ogma-cli -- check examples/demo.ogm
cargo run -p ogma-cli -- emit examples/demo.ogm
```
## Architecture
- diagnostics: spans and structured errors.
- syntax: lexer, AST and parser.
- bytecode: typed instruction representation, control-flow/stack verifier and backend interface.
- compiler: semantic checking and bytecode generation.
- optimizer: verified bytecode transformations and reusable control-flow/SSA analyses.
- runtime: independently usable VM with explicit fuel, output, stack and slot limits.
- ogma: public integration facade.
- cli: bounded input and command-line adapter.

The language currently supports immutable inferred/annotated bindings and explicit mutation, scope, arithmetic, boolean expressions, loops, branches and print. The bytecode verifier validates jumps, slot indexes, stack heights and instruction forms; runtime checks operand types, initialization, arithmetic and resource bounds. This is not a security sandbox for hostile multi-tenant code: process isolation and external memory/CPU limits are still required. A versioned portable bytecode format is available; native ABI compatibility is not promised.

See [architecture](docs/architecture.md) for boundaries and outstanding work.

## Functions
```text
fn factorial(n: int) -> int {
    if n <= 1 { return 1 }
    return n * factorial(n - 1)
}
print(factorial(6))
```
Module-scope functions have typed parameters and returns, forward calls, recursion, separate local frames and a configurable call-depth limit. Function bodies cannot capture entry locals. All reachable paths must return or loop. The verifier checks each function independently; the VM checks argument and return types and aggregate slot/operand limits.

## Portable artifacts
`cargo run -p ogma-cli -- build examples/functions.ogm functions.ogmb` writes a new module; `cargo run -p ogma-cli -- exec functions.ogmb` loads, verifies and executes it without the source. Existing output files are not overwritten. The module format has explicit magic/version, little-endian fields and bounded decoding.

## Optimization and embedding
`build-opt` enables the optional constant-folding pipeline. Each pass produces re-verified bytecode. The optimizer shares checked scalar semantics with the VM and leaves faulting operations intact. Optimized execution may consume fewer fuel units; the fuel budget measures actual instructions rather than source operations. Embedders can use `vm::execute_to` with a custom `OutputSink` for streaming or rejecting output while preserving output limits. No ambient native FFI is exposed.

## Modules
`import math; print(math.square(9));` loads `math.ogm` from the entry source directory. Libraries contain only imports and functions; all functions are exported. The host can replace module loading via `modules::ModuleResolver`; the library performs no implicit I/O. Imports are linked statically into one verified binary, including transitive dependencies. Cycles, missing imports, undeclared qualified calls, duplicate names and excessive source/depth are rejected. Stdin compilation does not resolve modules.

## Strings
The `string` type supports immutable UTF-8 values, escaped literals, typed parameters/returns, concatenation and equality. Values share reference-counted backing storage. Individual strings are bounded to 64 KiB, program string constants to 8 MiB, and runtime concatenation/output have separate byte budgets. Incompatible binary artifacts must be rebuilt from source. String operations are intentionally not constant-folded, preserving their allocation budget semantics.

Bytecode verification now includes bounded basic-block type analysis, exact operand-stack type joins, definite initialization of locals, and call/return signature checks. Compiler and verifier share operator signatures. The verifier does not change the wire format; malformed artifacts previously rejected only at runtime may now be rejected at load time.

## Arrays
Immutable homogeneous arrays use `int[]`, `float[]`, `bool[]`, `char[]` or `string[]` types, `[1,2,3]` literals, zero-based indexing and `len(a)`. Typed declarations without an initializer create empty arrays. Nested homogeneous arrays up to rank eight are supported, including jagged shapes, with exact element types. Mutation and array comparison are not supported. Each backing array has at most 1024 elements; total logical expansion is bounded and repeated references count toward output budgets. Versions 6/7 encode nested types, while versions 4/5 remain readable and are emitted for older constructs.

## Host capabilities
Declare `extern fn double(n: int) -> int;` and register the exact typed capability with `vm::host::Registry`. Use `vm::execute_with_host` to invoke it. Default execution, including the CLI, denies all host calls. Module-qualified external declarations use their fully qualified names. Calls and returned string/array data are budgeted and checked. Host callbacks are trusted Rust code and may have side effects or consume unbounded external resources; they are not isolated by the VM. The format includes host-call descriptors; earlier artifacts must be rebuilt.

## Resumable execution
`vm::Session` owns instruction position, call frames, contiguous reusable local slots and resource counters while borrowing the program, host and sink. `run_slice(n)` pauses after at most n instructions; total fuel and all other budgets persist. Completion and failure are terminal, so host side effects are not replayed. Metrics expose instruction count, calls, output and peak logical resource usage. The one-shot API uses the same engine; the binary format is unchanged.

The verifier and optimizer now share one basic-block CFG representation. The default optimization pipeline folds constants, simplifies known boolean branches and removes unreachable code; every pass is reverified. `cargo run --release -p ogma --example perf` runs a fixed workload and reports elapsed time, executed instructions and binary size. Timing is informational rather than a noisy CI pass/fail threshold.

Workspace packages omit explicit release numbers and disable publishing. Binary compatibility identifiers remain internal.

Parser construction bounds total expression-tree depth, not merely individual chains. Verification checks local slot types consistently across all reachable paths. The VM also meters work proportional to expensive operations (string processing, arrays, local slots and host results), independently of instruction fuel. These are logical resource limits, not wall-clock or process-level isolation.

## Language syntax
`let name = value` introduces an immutable binding; `let mut name: int = value` permits reassignment. Parameters and range variables are immutable. Use `for i in start..end` for an exclusive integer range with bounds evaluated once, `while` for conditional loops and `loop` for an unconditional loop. `break` and `continue` affect the nearest enclosing loop. Semicolons remain optional at newlines, closing braces and EOF; line breaks inside parentheses and brackets do not terminate statements. Legacy type-first declarations are rejected. Typed declarations without an initializer use a defined zero/empty value. See [language reference](docs/language.md).

Functions may return a final expression without a semicolon, or use a compact expression body (`fn square(x: int) -> int = x * x`). Conditional expressions (`let value = if ready { 1 } else { 0 }`) evaluate one branch and require identical branch types. Multiline parameter, argument and array lists accept trailing commas.

Ogma is named after Ogma, associated in Irish mythology with speech and the ogham alphabet. Pattern matching supports exhaustive scalar dispatch with one subject evaluation, duplicate/unreachable arm diagnostics, and typed result joins. Mixed integer/float comparisons preserve exact ordering at the integer precision boundary; mixed arithmetic still promotes to float.


Runtime stack limits are applied to executed instructions and aggregate active call frames, not unused function maxima. Calls reject insufficient result capacity before invoking host code. Cached dependencies still count toward the longest allowed import path, and custom optimizer passes are reverified at each boundary.


Disjoint lexical scopes and completed range/match temporaries reuse local slots of the same static type. Live bindings and parameters remain isolated; bytecode generation stays deterministic. No new bytecode opcode or format change is required.

Run a bytecode artifact in a separate, time-bounded host-free worker: `ogma exec-isolated program.ogmb 5000`. The worker retains VM resource limits; this is process isolation, not an OS sandbox.

Embedders can invoke an individual verified function through `vm::Session::invoke` or `vm::invoke_with_host`, with typed arguments, resource limits and a separate return value. Module entry is skipped.

On Linux, `ogma exec-limited program.ogmb 5000` additionally enforces OS address-space, CPU, core/file-size and descriptor limits using `/usr/bin/prlimit` (util-linux). It fails on unsupported platforms instead of falling back. This is not a filesystem/network sandbox.

Independent artifacts can be linked with `ogma link main.ogmb linked.ogmb --library math math.ogmb --bind twice math twice`. Bindings are explicit and type-checked; library entry code is not executed. Build/link publish completed files without overwriting existing destinations (requires hard-link support on the output filesystem).

Use `ogma build-compact main.ogm main.ogmb` to explicitly enable the compact optimization pipeline (dead stores, pure discarded operations, typed local-slot packing). Default `build-opt` behavior is unchanged.

Static linking also accepts `--bind-from @entry IMPORT LIBRARY FUNCTION` or `--bind-from IMPORTER IMPORT LIBRARY FUNCTION` to bind a dependency only in one input artifact. Do not mix this with global `--bind` in the same link invocation.

## Verification and repository portability
CI checks debug and release builds/tests on Linux, macOS and Windows, runs CLI examples, and separately checks the declared minimum Rust toolchain on Linux. Workflow triggers are independent of the default branch name. Workspace dependencies use relative paths, and the `ogma` executable, package names, source extension `.ogm` and artifact extension `.ogmb` are independent of the repository name.
