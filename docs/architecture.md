# Architecture and evolution
Dependency direction: diagnostics <- syntax <- bytecode <- compiler/runtime <- facade <- CLI. Runtime never calls the compiler. Backends consume verified Program; new frontends may generate Program without using the default parser.

Public APIs expose Result, not panic-based diagnostics. Safe Rust is enforced across crates. All jump targets and stack joins are checked before execution, and runtime limits are independent of compiler policy. Host input is size-bounded through the facade and CLI. Direct lower-level APIs are intended for trusted integrations with their own input policy.

Current design decisions: single-threaded stack VM, in-memory instructions, ASCII identifiers, explicit static scalar types, numeric promotion with possible precision loss. No promise of native-code speed or complete Python compatibility. Future work: function and module IR, call frames, richer values and garbage collection, typed control-flow verification, optimizations with semantic equivalence tests, portable serialized format/versioning, host capabilities and isolated execution. Native/JIT backends require separate design and benchmarks.

Implemented: module-scope typed functions, per-body verification, bounded explicit call frames, forward calls and recursion. Module imports, closures and serialized bytecode remain future work.
