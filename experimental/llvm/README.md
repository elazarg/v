# Can LLVM find a cheaper V implementation?

[The example](offset.vlib) promises four V steps for `return x + 4294967295 + 8;`.
The ordinary checker rejects it. LLVM's InstCombine finds `x + 7`. A Lean
validator checks the new expression and the existing V checker admits the
replacement under the original promise.

| Implementation | LLVM `add` instructions | V body steps | Four-step promise |
| --- | ---: | ---: | --- |
| Original | 2 | 6 | Rejected |
| Replacement | 1 | 4 | Accepted |

The two extra V steps per addition pay for the literal and operation. Reading
`x` and returning the result cost one step each. The experiment makes no
claim about native instruction counts, cycles or elapsed time. A call from a
pool still has separate invocation charges.

The [control-flow experiment](#can-llvm-remove-a-guard) takes a second
route through LLVM. It removes a redundant early return and checks which
path saves a step.

## Replay

From the repository root after `lake build`, with Python 3 and LLVM 21
(`opt-21`, `llvm-as-21`, `clang-21`, `llvm-readobj-21`) on PATH, run

```sh
python3 -B experimental/llvm/replay.py
```

The replay also folds to the identity (two steps) and to a negative LLVM
literal. It assembles annotated and erased IR and compares their bitcode
byte for byte. It compiles both and the optimized IR into native libraries
and samples the results at wrap and sign boundaries. The ordinary CLI checks
the emitted V files. Negative tests cover an altered constant, a poison flag,
an extra global, an export list and a three-step budget that the equivalent
replacement still exceeds.

To keep the generated files, choose a fresh output directory.

```sh
tmp=$(mktemp -d)
lake env lean --run experimental/llvm/Feedback.lean experimental/llvm/offset.vlib "$tmp/run"
cat "$tmp/run/"*.ll "$tmp/run/optimized.vlib"
.lake/build/bin/v check "$tmp/run/optimized.vlib"
```

A third argument to the driver supplies a candidate `.ll` file in place of
running `opt-21`. The same validator runs either way.

## Evidence and limits

1. [Feedback.lean](Feedback.lean) parses one V declaration and checks it with
   its budget removed to isolate type and scope errors. It reports the
   ordinary verdict with the declared budget intact. Only a single return
   of one word parameter plus zero or more word literals is supported.
   The borrowed array cannot be read or changed. There are no imports,
   exports, calls, locals, branches, loops or memory instructions.
2. `Annotated` pairs a typed SSA chain with a Lean proof that reification
   recovers the exact source expression. `Annotated.steps` relates its length
   to `Expr.cost` plus return. `annotated.ll` shows the origin and charges as
   comments. The proof stays in Lean. Erasure projects the chain and emits
   plain `source.ll` for `opt-21 -S -passes=instcombine`.
3. LLVM proposes a replacement. The decoder accepts only the exact printed
   module shape for a direct return or one unflagged wrapping add and return.
   Even an unfamiliar formatting change can cause rejection. Flags such as
   `nsw` could produce poison on overflow. Signed literals are converted
   modulo 2³².
4. `read_chain` proves that V's `Borrow.formula` reads the input plus the
   chain's modular offset in every environment. Matching offsets give a
   proof of equal reads for every word. A mismatch gives a counterexample
   at zero. This proof concerns the returned value. The work and refund
   can change, so this procedure cannot silently replace a running pool's
   accounting.
5. `Borrow.compile` checks the reconstructed V declaration with its original
   budget before the driver writes `optimized.ll` and `optimized.vlib`.
   The original file still fails ordinary checking. The main compiler has
   no LLVM dependency.

The theorem covers V expressions. The LLVM text reader and printers, the
interpretation of the allowed LLVM subset, native code generation and the
ABI remain outside that proof. The native runs are smoke tests. A faulty
optimizer cannot authorize a V replacement merely by reporting fewer
instructions.

## Propagation through a library

The [caller](stamp.vlib) borrows the generated helper and writes its result
into the first slot of a buffer. It exports only `stamp`. [The test](caller.py)
keeps the caller and [pool](client.v) fixed. For the control it removes the
original helper’s declared bound, allowing V to infer six steps. This isolates
the caller’s own failure.

| Check | Original with inferred cost | Validated replacement |
| --- | ---: | ---: |
| Helper body | 6 | 4 |
| Caller grant with a limit of 13 | 15, rejected | 13, accepted |
| Pool including setup and cleanup | Blocked at caller | 17 spent |

The pool draws 16, spends three on setup and gives the remaining 13 to
`stamp`. A final draw of one pays for cleanup. Moving one more credit to the
later draw fails the entry check even though the total stays 17. The helper
returns five on input 4,294,967,294. The caller’s two-cell and two-frame
limits stay fixed. All caller and pool checks use the ordinary V executable.

## What comes back from the machine?

The driver saves `feedback.json` only for an accepted replacement. It records
the original file, function, line, promise, sequences of wrapping additions,
V prices and the emitted symbol. After the driver command above, run

```sh
python3 -B experimental/llvm/observe.py "$tmp/run"
cat "$tmp/run/observations.json"
```

[The observer](observe.py) compiles the two IR files for x86-64 Linux and uses
`llvm-readobj-21` to read the ELF symbol bytes and compiler-reported stack
size. The replay runs it too. One LLVM 21 run gave these observations.

| Clang setting | Original kernel | Replacement kernel | Reported stack for each |
| --- | ---: | ---: | ---: |
| `-O0` | 9 bytes | 6 bytes | 0 bytes |
| `-O2` | 4 bytes | 4 bytes, identical encoding | 0 bytes |

At `-O2` Clang found the simplification even on the original IR. The V
saving is real in its own accounting. It gives no evidence of a speedup
on this target. The stack entry describes the leaf’s own reported frame,
excluding the cost of entering it and the rest of the program. These
observations belong to these particular object files. No observation or
report feeds the validator.

## Can LLVM remove a guard?

[`classify`](guard.vlib) tests the same word twice. The first guard
returns 5 when `x == 4294967295`. The second would return 6 on the same
condition, but reaching it already establishes that the test failed.
Every other input returns `x`.

The replay above includes this experiment. To inspect its files separately,
run these commands from the root.

```sh
tmp=$(mktemp -d)
lake env lean --run experimental/llvm/Guard.lean experimental/llvm/guard.vlib "$tmp/run"
cat "$tmp/run/"*.ll "$tmp/run/optimized.vlib"
.lake/build/bin/v check "$tmp/run/optimized.vlib"
```

[The driver](Guard.lean) emits two conditional branches and three returns.
Each LLVM `i64` carries a word in its low half and a return-site tag in its
high half. The fallback uses 0, the first guard uses 1 and the unreachable
guard uses 2. This makes the exits distinguishable even if all three return
the same word. `opt-21 -S -passes=simplifycfg` produces a single comparison,
a zero extension and a select. The driver decodes this exact shape, checks
the predicate, tag and result, then gives V a single early return followed
by the original fallback.

V rejects the original three-step promise. The baseline uses `steps infer`
so that both programs can run. Work and refunds below cover the function
body only.

| Input | Result | Original work / refund | Replacement work / refund |
| --- | --- | --- | --- |
| 4294967295 | 5 | 3 / 1 | 3 / 0 |
| Any other word | x | 4 / 0 | 3 / 0 |

`lower` proves that the two guards reconstruct the parsed V body.
`validate` proves the reconstructed candidate has the expected V syntax
and the two packed results agree for every input. `Guards.receipt` derives
the path costs using V's `Tail.guardEq`. For the declarations in this
example, `compiled_receipt` additionally checks the actual `Borrow.compile`
and `Program.run` results for every input, borrowed buffer and amount of
spare space. Both runs return successfully with the original buffer and
zero scratch. Their reservations and refunds can differ.

[The tests](guard.py) run both paths through V pools, inspect a borrowed
word after each call and sample both native kernels. A second case sets
the key to 5, so returning `x` unconditionally would pass a value-only test.
Negative controls change the predicate, returned value, tag, extension
flags, reachability of the second guard and budget. The LLVM text and ABI
remain outside the Lean proof. This case has no array accesses, allocation
or failure exits. A bounds check would need additional evidence about
memory and the consequences of a failed check.
