# Project review · 15 December 2026

Reviewed [41368bc](https://github.com/elazarg/v/tree/41368bc5769cafd61199ac2068faf4fdac583bdb). This records findings at that revision. A fresh reviewer worked independently without project history. Separate reviews examined Lean guarantees and trial methodology. The checks below ran in the existing checkout.

**V is ready to demonstrate a bounded library handling refusal, retry and cleanup.** The most compelling demonstration is changing the implementation under a funded caller. The hardest part for an author is working out which conclusions survive that change. The independent reviewer picked the following example and found both implementation issues below. We reproduced all three.

## What does a client know?

The [sample log client](../examples/library/sample-log-pair.v) appends through a contract and edits a second buffer. Its two providers pass the same replacement check. At 20 cells they leave identical arrays, including an empty scratch buffer.

| At 20 cells and two frames | Direct | Buffered |
| --- | ---: | ---: |
| Least accepted draw for this pool | 26 | 30 |
| Work in `submitSamples` | 18 | 22 |
| Peak cells in the pool | 9 | 10 |
| Sufficient grant inferred for `submitSamples` on this input | 29 | 29 |

Run from the repository root after `lake build`. The sweep intentionally includes rejections.

```sh
v=.lake/build/bin/v
lib=examples/library
"$v" check "$lib/sample-log-buffered.vlib" --against "$lib/sample-log.vlib" appendSamples
dir=$(mktemp -d)
cp "$lib"/sample-log*.vlib "$dir/"
for provider in sample-log sample-log-buffered; do
  sed "s/sample-log-buffered.vlib/$provider.vlib/" "$lib/sample-log-pair.v" > "$dir/client.v"
  "$v" check "$dir/client.v"
  "$v" explore "$dir/client.v" --cells 20 --draw 25,26,27,28,29,30,37
done
```

Each array enters with one element and capacity one. The [capacity parameter](Ownership.md#paired-owners) is their combined four cells minus one. Both builds infer `capacity + 26` for the call and `2*capacity + 8` free cells for progress. That gives a sufficient grant of 29 and 14 free cells, with 16 available. Six credits for setup and two drops give a conservative draw of **37**. At a draw of 29 the buffered call itself succeeds, then the last drop fails admission.

This is expected. [Replacement](Modularity.md#checking-a-replacement) checks selected promises. [Pool checking](../V/Pool.lean#L603-L621) follows a concrete execution. An author should be able to ask for the common sufficient grant and progress allowance alongside the linked call's need, observed spending and remaining obligations. Label the scope of each figure. A common call bound alone cannot price arbitrary subsequent branches.

## Two implementation issues

1. **High priority · A rejected push can do expensive work.** [Pool quoting](../V/Transfer.lean#L242-L255) evaluates the expression before admission. Word bindings, tests and call arguments [check first](../V/Transfer.lean#L163-L175). With zero liquid steps, a chain of 30 helpers calling the predecessor twice timed out after two seconds in `push`. The same expression in a word binding immediately reported a need for 8,589,934,588 steps. This affects checker availability on rejected programs. We found no bypass of the ledger for admitted pools.

   A deterministic regression needs no timeout. The following pool reports a missing handle. Replace the push with `word z = f(absent);` and it reports insufficient steps before looking up the handle. Gate `expr.readCost` before evaluation for both queues and arrays, then charge it once. Extend the [existing tests](../tests/word_functions.py#L133-L150).

   ```v
   pool steps 1 cells 4 slots 0 frames 0 {
     fn f(word n) returns word steps infer { return n; }
     draw 1; array a; push a f(absent); drop a;
   }
   ```

2. **High priority · Pipe protocol errors lose receipts.** [Installation](../V/PipeSession.lean#L107-L119) settles before validating the exit. On error the [driver](../V/PipeDriver.lean#L148-L173) reconstructs counters from the previous session. Save this library as `bad.vlib` and run `printf a | .lake/build/bin/v pipe bad.vlib bad --width 1 --steps 100 --frames 5 --meter`.

   ```v
   exits Action { End(array, array); }
   own fn bad(array, array, word event) returns Action {
     first { trim 1; match { ok {} short {} } }
     wrap Action.End;
   }
   ```

   The shape rejection is correct. The reported `attempts=1 read=0 needed=0 spent=0` omits both the consumed byte and the completed call. A handler returning `Read` at EOF also loses its charge. A malformed resume can skip the meter entirely. In [numbered](../examples/io/numbered.vlib), replace the first borrow inside `resumeLine` with the trim above. Input `A` emits the prefix before failing without counters. Carry the latest settled receipt through errors, track confirmed delivery separately, and cancel only if the owner is still suspended. In control runs with a full device and a closed pipe, the unchanged example cancelled once and ended with zero held credit.

## What to prove and simplify

After the two fixes, prioritize one end-to-end replacement example for the [0.1 milestone](Roadmap.md). Show the two funding figures, prove where the common one comes from and test whether a new author can use it. The next library change should remove a restriction exposed by that exercise. Defer new resource kinds until a client needs them.

- **Connect the source client to the substitution theorem.** [The checked binding theorem](../V/CheckedBinding.lean#L11-L39) reaches settlement for a typed call given two successful lookups. Prove those lookups by linking the same client against two provider tables. Start with one wrapper and an unchanged continuation, following the [linked append proof](../V/ArrayRefinement.lean#L363-L394). Keep functional equivalence a separate claim.
- **Track identities separately from quantities.** A hand-written Lean body returning the first sink twice can have the [same flow and readiness](../V/LinearComposition.lean#L24-L33) as doing nothing. Both sinks have the same [tag and room](../V/Linear.lean#L102-L124). We checked that witness in Lean. No V source exploit was found, and [the driver checks both keys](../V/PipeRecovery.lean#L16-L21). Prove that compiling a V body preserves the multiset of sink identities through sequencing, products and matches. Keep the host check.
- **Make ordinary refactoring work.** The shared [scalar evaluator](../V/WordExpr.lean) is a useful precedent. In [sample capture](../examples/library/sample-capture.vlib#L14-L20), adding a call to the existing empty helper before the append fails with “each length branch must contain one void helper call”. The [batch rule](../V/ArrayChecker.lean#L414-L461) depends on syntax. Check the effect of a sequence, including the extra call cost, then reuse the capped rule when the effect qualifies. Keep the rejection for a full arm that can grow.
- **Keep the machine model explicit.** A [formula](../V/ArrayExpr.lean#L38-L64) pairs an evaluator with a price. Prove evaluation counts for a small independent word semantics before extending optimizer guarantees. The [LLVM replay](../experimental/llvm/README.md) saved V steps even where optimized native code was identical. Keep target observations separate. Likewise the [terminal](../V/Terminal.lean#L5-L32) uses natural numbers and its own grammar. Keep it a separate example until it can use library operations with explicit conversions.

## How much evidence do the trials provide?

[Trial 13](../trials/13-cross-model/REPORT.md) is good evidence that an unfamiliar AI author can implement a fixed-buffer task. Its [290 schedules](../trials/13-cross-model/score.py#L18-L51) cover 145 inputs in two call orders, with at most 31 words. We added `let boundary = x % 65536;` to [opB](../trials/13-cross-model/attempt-1.vlib#L66-L87) in a temporary copy and used it for both divisors on line 87. It still passed 290/290. On `[65534, 2, 65536, 2]` with `x=65536, y=0`, it merges across the boundary. The original correctly returns two descriptors. The scorer also accepts an extra exported function despite the [two-export requirement](../trials/13-cross-model/author.txt). The archived submission meets that requirement.

Preserve the original result. Add a separate regression set with independently chosen boundary values, longer inputs and an export check. For the next unseen trial, give an unfamiliar author two independently written owning providers. Ask them to predict admission, repair an underfunded call and account for cleanup from public contracts. Include a resource-compatible behavioral fault. A human author would also test readability, which the AI trials leave open.

**Verification.** `lake build`, `lake test` and `bash tests/replay.sh` passed. The [replay script](../tests/replay.sh#L11-L14) uses today's checker against archived expectations. It does not recreate the historical binaries or repeat blind authorship. The six [isolated studies](../experimental/README.md) also ran successfully. The review used targeted probes. It did not audit every proof.
