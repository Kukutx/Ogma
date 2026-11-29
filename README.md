# PyCompiler
A Rust-first embeddable language infrastructure, not a Python implementation. The historical Go implementation is preserved in the master branch and Git history, not in this source tree.

## Build
```sh
cargo test --workspace
cargo run -p pyc-cli -- run examples/demo.pyc
cargo run -p pyc-cli -- check examples/demo.pyc
cargo run -p pyc-cli -- emit examples/demo.pyc
```
## Architecture
- diagnostics: spans and structured errors.
- syntax: lexer, AST and parser.
- bytecode: typed instruction representation, control-flow/stack verifier and backend interface.
- compiler: semantic checking and bytecode generation.
- runtime: independently usable VM with explicit fuel, output, stack and slot limits.
- pycompiler: public integration facade.
- cli: bounded input and command-line adapter.

The language currently supports typed/inferred variables, scope, arithmetic, boolean expressions, loops, branches and print. The bytecode verifier validates jumps, slot indexes, stack heights and instruction forms; runtime checks operand types, initialization, arithmetic and resource bounds. This is not a security sandbox for hostile multi-tenant code: process isolation and external memory/CPU limits are still required. No stable bytecode serialization or ABI is promised.

See [architecture](docs/architecture.md) for boundaries and outstanding work.
