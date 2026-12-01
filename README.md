# Ogma

Ogma is a statically typed, expression-oriented language written in Rust and designed to be embedded. Source is compiled to typed stack bytecode, verified, optionally optimized, and run by a VM with explicit resource limits. Programs can also be saved as portable bytecode artifacts and run without the source.

The name comes from Ogma, associated in Irish mythology with speech and the ogham alphabet.

```text
fn factorial(n: int) -> int {
    if n <= 1 { return 1 }
    return n * factorial(n - 1)
}
print(factorial(6))
```

## Build and run

Requirements: Rust 1.85 or newer. Linux, macOS and Windows are supported.

```sh
cargo test --workspace
cargo run -p ogma-cli -- run examples/demo.ogm
cargo run -p ogma-cli -- check examples/demo.ogm
cargo run -p ogma-cli -- emit examples/demo.ogm
```

The CLI binary is `ogma`. Sources use the `.ogm` extension and bytecode artifacts `.ogmb`.

| Command | What it does |
| --- | --- |
| `check FILE` | Compile and verify |
| `emit FILE` | Print the bytecode as text |
| `run FILE [fuel]` | Compile and run; fuel defaults to 1,000,000 instructions |
| `build FILE OUTPUT` | Write an artifact |
| `build-opt FILE OUTPUT` | Write an artifact using the default optimization pipeline |
| `build-compact FILE OUTPUT` | Write an artifact using the compact pipeline (also packs slots and removes dead stores) |
| `exec ARTIFACT [fuel]` | Load, verify and run an artifact |
| `exec-isolated ARTIFACT [timeout-ms]` | Run an artifact in a separate worker process with a wall-clock limit |
| `exec-limited ARTIFACT [timeout-ms]` | Same, with OS resource limits through `/usr/bin/prlimit` (Linux only) |
| `link ENTRY OUTPUT ...` | Statically link independent artifacts |

`-` reads the input from stdin. Build and link commands never overwrite an existing file; publishing needs hard-link support on the output filesystem.

```sh
cargo run -p ogma-cli -- build examples/functions.ogm functions.ogmb
cargo run -p ogma-cli -- exec functions.ogmb
ogma link main.ogmb linked.ogmb --library math math.ogmb --bind twice math twice
```

`--bind IMPORT LIBRARY FUNCTION` binds an import in every input. `--bind-from FROM IMPORT LIBRARY FUNCTION` binds it only in one input, where `FROM` is a library name or `@entry`. The two forms cannot be mixed in one invocation.

## Language

- Bindings are immutable by default (`let x = 1`); `let mut x: int = 1` allows reassignment. Typed declarations without a value start at zero or empty.
- Types: `int`, `float`, `bool`, `char`, `string` and immutable homogeneous arrays such as `int[]` and `string[][]` (rank up to eight).
- Control flow: `if`/`else`, `while`, `loop`, `for i in start..end`, `break`, `continue`, and exhaustive `match` over scalar values.
- `if` and `match` are expressions. Functions can return a final expression or use an expression body: `fn square(x: int) -> int = x * x`.
- Module-scope functions with typed parameters and results, forward calls and recursion. Functions do not capture outer locals.
- Semicolons are optional at line ends; line breaks inside parentheses and brackets do not end a statement. Trailing commas are accepted in lists.
- `import math` loads `math.ogm` from the entry file's directory; imports are linked statically into one program.
- `extern fn double(n: int) -> int;` declares a host capability.

Overflow, division by zero, out-of-range indexing and exhausted budgets are runtime errors. See the [language reference](docs/language.md).

## Embedding

The `ogma` crate is the public facade. It compiles source (`compile`, `run`, `modules::compile_with_sources` with a custom `ModuleResolver`) and re-exports the bytecode, optimizer and VM crates.

- `vm::execute_to` streams output through a custom `OutputSink`.
- `vm::Session` runs a program in slices (`run_slice`), can be cancelled between slices, supports optional tail calls and reports metrics.
- `vm::Session::invoke` and `vm::invoke_with_host` call one function directly with typed arguments.
- `vm::host::Registry` registers typed host callbacks; `vm::execute_with_host` makes them available. Default execution, including every CLI command, denies all host calls. `Registry::prepare` checks every required capability before execution starts.
- `bytecode::codec` encodes and decodes artifacts; decoding always re-runs the verifier.
- `bytecode::link` links artifacts, computes dependency closures and removes unused bodies.

Host callbacks are trusted Rust code: the VM checks their signatures, arguments and results but cannot limit their side effects or resource use.

## Safety model

- All crates forbid `unsafe` code, and public APIs report errors through `Result`.
- The verifier checks jumps, stack heights, operand and local types, definite initialization, call signatures and host-call descriptors before anything runs. The VM repeats its own runtime checks.
- The VM enforces logical limits: fuel, work, stack, slots, call depth, string and array allocation, output and host calls.
- `exec-isolated` and `exec-limited` add a process boundary and wall-clock or OS limits.

Ogma is not a sandbox for hostile multi-tenant code. Logical limits do not bound wall-clock time or memory use, and process isolation does not block filesystem or network access. Run untrusted code under external OS isolation as well.

## Layout

```text
crates/diagnostics  spans and structured diagnostics
crates/syntax       lexer, AST and parser
crates/bytecode     instructions, verifier, CFG, codec, linker, source maps
crates/compiler     semantic checks and code generation
crates/optimizer    verified transformations and SSA analyses
crates/runtime      VM, sessions and host capabilities
crates/ogma         public facade and source modules
crates/cli          the ogma executable
examples/           sample programs
docs/               architecture and language reference
```

See [docs/architecture.md](docs/architecture.md) for the design, bytecode format, resource model and limits.

## Verification

```sh
cargo test --workspace
cargo test --workspace --release
cargo run --release -p ogma --example perf
```

GitHub Actions runs a warnings-denied check, debug and release tests, the CLI examples and the perf example on Linux, macOS and Windows with the latest stable Rust, plus a check and test job on Rust 1.85.

## License

Licensed under either of [Apache License 2.0](LICENSE-APACHE) or [MIT License](LICENSE-MIT), at your option.
