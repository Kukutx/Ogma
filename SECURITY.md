# Security policy

## Reporting a vulnerability

Report it privately through [GitHub's private vulnerability reporting](https://github.com/Kukutx/Ogma/security/advisories/new), not in a public issue or pull request. Please include:

- the commit or version you tested;
- a minimal source file or bytecode artifact that shows the problem, and the command you ran;
- what it allows, for example a verified artifact that makes the VM read out of bounds, panic, or exceed a limit it should enforce.

This is a personally maintained project. Reports are acknowledged as soon as possible, without a guaranteed response time. With your permission, the fix credits you.

## Scope

In scope: the bytecode verifier, the artifact decoder, the VM's runtime checks and logical limits (fuel, work, stack, slots, call depth, allocation, output, host calls), and the `exec-isolated` / `exec-limited` process boundary.

Out of scope: side effects of host callbacks (they are trusted Rust code), and wall-clock time or memory use beyond what the logical limits cover. As the README says, Ogma is not a sandbox for hostile multi-tenant code; run untrusted programs under OS isolation as well.

## Supported versions

Only the latest commit on `master` is maintained.
