# Architecture and evolution
Dependency direction: diagnostics <- syntax <- bytecode <- compiler/runtime <- facade <- CLI. Runtime never calls the compiler. Backends consume verified Program; new frontends may generate Program without using the default parser.

Public APIs expose Result, not panic-based diagnostics. Safe Rust is enforced across crates. All jump targets and stack joins are checked before execution, and runtime limits are independent of compiler policy. Host input is size-bounded through the facade and CLI. Direct lower-level APIs are intended for trusted integrations with their own input policy.

Current design decisions: single-threaded stack VM, in-memory instructions and versioned binary modules, ASCII identifiers, explicit static scalar types, numeric promotion with possible precision loss. No promise of native-code speed or complete Python compatibility. Future work: function and module IR, call frames, richer values and garbage collection, typed control-flow verification, optimizations with semantic equivalence tests, portable serialized format/versioning, host capabilities and isolated execution. Native/JIT backends require separate design and benchmarks.

Implemented: module-scope typed functions, per-body verification, bounded explicit call frames, forward calls and recursion. Closures remain future work.

Binary format v1: 8-byte magic/version, u32 body count, each body has length-prefixed UTF-8 name, parameter types, optional return type, slot/instruction counts, then fixed 17-byte instructions (u8 opcode, u64 operand, u32 span start/end). Decode rejects malformed or oversized inputs and re-runs Program verification. There is no signature/authentication layer; loading is not permission to execute trusted native code.

The optimizer is a separate crate with a Pass interface, initially a basic-block-aware constant folder. Jump targets are remapped and each transformed module reverified; faulting operations are not folded. Runtime and optimizer share scalar arithmetic in bytecode::eval. The host output capability is fallible and budgeted; hosts must account for their own side effects and resource usage. Optimization can change instruction/fuel counts. Native FFI and other host capabilities remain unimplemented.

Module linking is a deterministic AST-level namespace pass with an explicit resolver capability, bounded graph traversal and cycle detection. Direct imports are required, not transitive visibility. All library functions are public for now; no module globals, initialization, package versions, separate object files or dynamic linking. Source diagnostic byte offsets are still local to the originating source; full cross-file source maps are future work.
