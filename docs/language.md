# Ogma language reference

The language is statically typed and embeddable. Its syntax takes inspiration from Rust and Go without claiming source compatibility.

```text
fn sum(values: int[]) -> int {
    let mut total: int = 0
    for i in 0..len(values) {
        total = total + values[i]
    }
    return total
}

let values = [1, 2, 3, 4]
print(sum(values))
```

- Bindings are immutable unless declared with `let mut`. Parameters and range variables are immutable; lexical shadowing is permitted in inner blocks.
- Types are `int` (signed 64-bit), `float` (64-bit), `bool`, `char`, `string`, and homogeneous immutable arrays `T[]`, including nested arrays up to rank eight (`int[][]` etc.). An explicit typed declaration without a value is zero/empty initialized.
- Statements end at a semicolon, a qualifying newline, a closing brace or EOF. Parentheses and brackets suppress newline insertion. Operators and a following block opener continue a line.
- Ranges use `start..end` with an exclusive upper bound. Both bounds are evaluated once, before the iterator binding is introduced. Empty or reversed ranges execute no iterations.
- `loop`, `while`, `for`, `break`, `continue`, `if / else if / else` are supported.
- Functions use `fn name(parameter: Type) -> Type`. All reachable terminating paths return a value. Modules use explicit imports and qualified names. Host capabilities use `extern fn` and explicit registration.
- Arithmetic overflow, division by zero, invalid indexing and exhausted execution budgets produce diagnostics.
- The current compiler emits verified portable bytecode. Native code generation, generics, algebraic data types and general expression-valued statement blocks are not yet implemented.

## Expression-oriented forms

```text
fn abs(x: int) -> int = if x < 0 { -x } else { x }

fn square(x: int) -> int {
    x * x
}

let value = if true { square(4) } else { 0 }
print(value)
```

A final expression in a function block is an implicit return only when it is not terminated by a semicolon. An expression-bodied function uses `=`. Conditional expressions require an `else`, identical result types, and one expression per branch; `else if` is supported. A statement-form `if` remains distinct and does not implicitly return. Trailing commas are accepted in parameter, argument and array lists.

## Pattern matching

```text
fn classify(n: int) -> string = match n {
    -1 => "negative",
    0 => "zero",
    _ => "other",
}
```

A match evaluates its subject once. Integer, boolean, character and string literal patterns must have the subject's exact type. A wildcard covers the remaining values and must be last. Boolean matches may cover both boolean values without a wildcard. Duplicate, unreachable and non-exhaustive arms are rejected. All arm results have the same type. Arms are separated by commas or qualifying newlines. Signed integer literals include the minimum signed 64-bit value. Integer/float comparisons are exact even beyond the float's integer precision; mixed arithmetic still promotes to float.
