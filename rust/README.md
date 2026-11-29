# PyCompiler — Rust rewrite

A dependency-free library and CLI for a small statically typed language. The original Go implementation remains at the repository root. This is not a CPython implementation: the original example uses brace-delimited blocks and semicolons, and this dialect retains that syntax.

## Run
Requires Rust 1.70 or later.
```sh
cd rust
cargo test
cargo run -- check examples/demo.pyc
cargo run -- emit examples/demo.pyc
cargo run -- run examples/demo.pyc
```
The run command optionally accepts a maximum instruction count; default 1,000,000. Use "-" for stdin.

## Design
- lexer: typed tokens, UTF-8 byte spans, comments, decimal numbers and character literals.
- parser: structured AST, precedence, block scoping syntax, typed declarations, inferred let, assignment, if/else, while, print, and expression statements.
- compiler: lexical scopes, static type checking, int-to-float promotion, bytecode, short-circuit logic and control-flow jumps.
- VM: stack, local slots, checked integer operations, finite floating-point results, bounded instruction count and collected output.
- Library API: compile(source), run(source, fuel), and vm::execute(program, fuel). CLI exposes check, emit and run.

Types: int (signed 64-bit), float (64-bit), bool, char (Unicode scalar). Typed declarations without initializers use zero/false/NUL; let requires an initializer. Identifiers are ASCII. Integer division truncates toward zero, float conversion can lose integer precision, and comments use # or //.

## Scope and verification
Tests cover the original arithmetic example, precedence, scopes, loops, short-circuiting, diagnostics, integer overflow and instruction exhaustion. Not yet executed in the authoring environment. No claim of full Python compatibility, native code generation, optimization, strings/collections, functions, modules, closures, FFI or package management. The VM's instruction budget is not a full sandbox or memory limit.

Future extensions can add function signatures, call frames, richer types and pluggable code-generation backends without coupling them to the lexer or CLI.
