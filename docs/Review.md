# Independent code review and follow-up

See also the [15 December project review](ProjectReview.md) for the later assessment of portability, admission, I/O and the library trials. [Milestone 45](Roadmap.md#milestone-45-results) records the follow-up.

An independent Astra 6.3 reviewer started without project history on 13 December 2026. The reviewer used the existing executable to reproduce the issues below. The integration run verified the changes on a rebuilt executable. These are development checks on known examples.

## Linking

**An import could depend on its siblings.** A library calling a hidden helper from either arm of `if len(dst) < k` failed in isolation but succeeded if its client imported the helper first. The visibility walk skipped the length branch. [ArrayStmt.calls](../V/PoolSyntax.lean) now visits both arms and explicitly handles every statement constructor. The workload harness uses the same traversal. [CLI tests](../tests/cli.sh) isolate each arm and exercise the missing import.

**A budget could apply to a different function.** A register function and an array function could both be named `ping`. The register price was one step with no frame, while the array quote was zero steps with one frame. [Pool preparation](../V/Pool.lean) now rejects collisions between register names and array or ownership functions before execution. The CLI tests exercise checking, tracing, running, pricing and quoting.

## Reproducing a compiler decision

For a function that immediately returns the first element, the default proof gives four steps. The all-visits proof gives `3*n + 3`, a better fit at zero. Automatic search could choose the latter and report only the call mode. A subsequent direct quote for zero words reserved four steps again.

[Array pricing](../V/ArrayPricing.lean) now retains the proof selection. Both CLI commands accept `direct-all` and `inline-all` to reproduce that choice. Direct calls still honor explicit public contracts. The [pricing regressions](../tests/cli.sh) check an inferred function, a wrapper and an explicitly padded implementation.

## Checking large batches

The old kernel converted its entire source to a list and combined work and peak on return from recursion. [Kernel.scan](../V/BatchKernel.lean) now reads the original array in index order. Its accumulated charge plus the remaining grant stays within the original grant. The proof also tracks capacity and the remaining growth allowance.

With two million source words and a no-op helper, medians of three alternating runs of the old and new kernels gave these peak resident sizes. Each measurement used a fresh Linux process and GNU time. Both builds reported 8,000,017 pool steps and 2,000,002 peak cells for the batch.

| Workload | Before, KiB | After, KiB |
| --- | ---: | ---: |
| Construct and drop source | 58,908 | 65,616 |
| Construct, visit and drop | 179,968 | 67,780 |

The [memory regression](../tests/pool_memory.py) checks the difference against the input-only control. These measurements describe the checker on this host. They do not establish a general bound on checker memory.

**Pricing the same helper many times** also had a separate cost. The checker enumerated every possible growing length when a visit used `bits(n)`. The [proved rewrite](../V/VisitSum.lean) now sums linear combinations of lengths and shifted bit lengths using a prefix formula. A CLI regression quotes 2^40 growing visits with price `4*bits(n)+7`, obtaining 179,220,395,327,498 body steps including setup. The quotation does not allocate the corresponding input.

## Open proof obligation

The [register compiler](../V/Sharing.lean) proves preservation of register effects. The array price certificate proves step and frame bounds for each candidate. A general proof that array implementations preserve results, contents, capacity, and refusal behavior remains open. The current differential tests compare those observations. Prove this relation before moving an allocation across an edit or relying on implementation substitution in client proofs.

## Compiler structure

The follow-up review after [trial 09](../trials/09-stock/REPORT.md) found repeated decisions in the parser, import checks and workload harness. The following boundaries describe the current implementation.

| Decision | Where it belongs | Regression |
| --- | --- | --- |
| Which grammar consumes a token? | [Entry points](../V/Parser.lean) choose the driver. [Pool declarations](../V/Parser/Pool.lean) share one import and declaration region with libraries. | [Import placement and sequence order](../TestSuite/Parsing.lean) |
| Which declarations does this statement reference? | [Pool syntax](../V/PoolSyntax.lean) keeps owner calls, borrowed array functions and type names distinct. [Linking](../V/Library.lean) checks these names against each module's imports. | [Nested references](../TestSuite/Parsing.lean) and [traced reachability](../Workloads.lean) |
| Which constructors can the caller use? | [TypeEnv](../V/LinearTypes.lean) stores each source declaration with its resolved port. Only the defining module can wrap it. Public exits permit matching. Primitive results require the corresponding operation. | [All primitive ports and both declaration kinds](../TestSuite/LinearTypes.lean) |
| Which implementation did the CLI select? | [ArrayPricing.Mode](../V/ArrayPricing.lean) describes inlining and loop pricing. Both `price` and `quote` recognize the same names. Automatic search remains a separate operation. | [Named mode round trips](../TestSuite/ArrayCalls.lean) and [CLI quotes](../tests/cli.sh) |

The [shared block reader](../V/Parser/Tokens.lean) checks closing braces and collects statements in reverse order. Array, ownership and pool bodies become lists in source order. Register and terminal bodies become right-associated trees whose final command has no trailing skip. Each grammar still consumes its own statement terminators. That distinction matters for pool operations with nested branches and a final semicolon.

The [test driver](../Tests.lean) calls focused suites in [TestSuite](../TestSuite), then the example workloads and CLI regressions. To check a single module during development, run `lake build TestSuite.Parsing`. Use `lake test` to execute the tests. The [trial replay](../tests/replay.sh) takes a private copy of the built CLI at startup so a concurrent relink cannot change the executable between cases.

## Reproduction

```sh
lake build
lake test
python3 tests/pool_memory.py .lake/build/bin/v --check
python3 tests/selection_baseline.py --require-tight
bash tests/replay.sh
```
