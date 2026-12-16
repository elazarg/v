# V

V is an experimental programming language where a function can fail to compile for being too expensive. You can give it a budget or ask V to infer one.

```v
fn encode(mut array buf, word previous) steps infer {
  for sample in buf {
    set sample = sample - previous;
    set previous = previous + sample;
  }
}
```

This [encoder](examples/library/codec.vlib) replaces each sample with the change since the last one. Starting from 8, it turns `[11, 15]` into `[3, 4]` in place.

V infers **at most `9*n + 1` steps**, one stack frame and no change in capacity for an array of length `n`. Change `steps infer` to `steps at_most 9*n` and the checker finds a counterexample. Even an empty array costs one step.

```text
in encode: cannot prove 9*n + 1 ≤ 9*n by coefficient comparison (at n=0, estimate 1 exceeds limit 0)
```

V checks **resource admission**. Steps are abstract charges. Pure word helpers can also [publish a bound or an exact formula for the result](docs/Language.md#bounded-word-loops-and-result-promises). An exact formula guarantees that a replacement returns the same word for every input. Resource checks alone can still admit a provider that returns the wrong data or takes a different exit. The [verification guide](docs/Verification.md) distinguishes independent execution models, internal accounting proofs and executable tests.

**New language work targets [V2](greenfield/README.md)** in `greenfield/`. See the [research goal](greenfield/Goal.md) and [guide to the proofs](greenfield/Verification.md). It can [find the least storage that guarantees delivery](greenfield/Pool.md) and [recheck the same client after a provider change](greenfield/Log.md). Build it with `cd greenfield && lake build`.

The root build still runs the original V checker for compatibility and differential testing. The `pre-greenfield` tag preserves the starting point. V2 now checks [procedure exit promises and public owner measures](greenfield/Postconditions.md). It proves [portable admission](greenfield/Modules.md#portable-admission) for a fixed client across conforming procedure changes. Exact array delivery is checked with the linked providers.

## Try it

With [Lean 4.37.0](lean-toolchain) and Lake installed, run these from the repository root.

```sh
lake build
lake exe v explore examples/library/ingest.v --cells 8,9,11
lake exe v check examples/library/codec.vlib
```

[Follow one request from refusal to retry](examples/README.md). With eight cells and eleven cells the program spends exactly 46 steps. Only the larger pool delivers the sample. With nine cells, retrying works and costs nine extra steps.

## Audit the research

The project studies what AI authors can implement and predict from public contracts. The examples are small enough for a human reviewer to check the arithmetic and challenge the conclusions. Try these after `lake build`.

1. [Count calls to a timer helper](docs/Language.md#count-the-evaluations). Predict which copies will fit and why an unsuccessful stream still does work.
2. [Replace a library](examples/sample-log/README.md). Budget for retry and cleanup, then try a provider that passes the resource check but writes the wrong data.
3. [Extract a writing helper](docs/Interactions.md#can-a-helper-perform-the-store). Check which positions survive a call and how much it adds to the cost. Then [collect meter counts twice](docs/Interactions.md#extract-a-helper-from-an-amortized-loop) to expose an incorrect store.
4. [Follow two sink keys](docs/Verification.md#follow-two-sink-keys). See how a body can satisfy its budget while returning the same handle twice.
5. [Relink the helpers in two array scans](docs/Verification.md#relink-a-sequence-of-scans). Check that the new helpers preserve every output word and the final cursor while lowering the ceiling from `51*n + 10` to `34*n + 10`.
6. [Compare two closed pools](docs/Modularity.md#compare-two-closed-executions) with `v compare LEFT.v RIGHT.v`. See the first changed word or owner exit, even if both programs later discard the data.
7. [Inspect the Lean claims](docs/Verification.md). Check which inputs each theorem covers and which assumptions it uses.

```sh
.lake/build/bin/v explore examples/library/guarded-work.v --cells 5,6,7
python3 -B tests/guarded_work.py
python3 -B tests/sample_log_demo.py
.lake/build/bin/v check examples/exact-words/compact.vlib --against examples/exact-words/scan.vlib --scan accumulate
.lake/build/bin/v trace-index examples/library/shipping.v
python3 -B tests/sample_extract.py
python3 -B tests/stride_edit.py
python3 -B tests/redirect.py
lake env lean tests/Audit.lean
```

For a first attempt on an unfamiliar task, try [two rounds of queue service](trials/15-queue-service/REPORT.md). The AI author predicted exactly 144 steps. A one-word change to the program keeps that budget and serves the wrong queues. An [exhaustive development check](docs/Evaluation.md#small-queue-controls) tests six resource-compatible faults on the same task. The [evaluation archive](docs/Evaluation.md) separates these controls from the first submissions.

## Reuse an array library

Save this as `demo.v` in the repository root and run `lake exe v trace demo.v`.

```v
pool steps 27 cells 4 slots 0 frames 1 {
  use "examples/library/codec.vlib";
  draw 27;
  array samples;
  push samples 11;
  push samples 15;
  call encode(samples, 8);
  drop samples;
}
```

`use` resolves paths relative to the file containing it. Put array functions in a `.vlib` file or inside a pool. Here `drop` releases the array and the trace shows its final contents.

The trace accounts for all 27 steps. The encoder spends 19, dispatch costs one, and the array operations cost seven. The two samples and the array header occupy three cells. Resizing briefly needs a fourth.

## What can a library promise?

A function can take ownership of an array and make a different promise on each exit. This [library](examples/library/prepare.vlib) reserves space through a private ticket, then cancels the reservation. Its [client](examples/library/booking.v) only sees the two exported names.

```v
use "booking.vlib";
export Room, prepare;

exits Room { Reserved(array); Full(array); }

own fn prepare(array, word width) returns Room
prove {
  progress with 0 free_cells;
  grant <= capacity + width + 11, extra_cells <= 2*capacity + width, frames <= 2;
  on Reserved spare >= width;
} {
  call contract order(width);
  match {
    Ready { call contract releaseTicket(); wrap Room.Reserved; }
    Refused { wrap Room.Full; }
  }
}
```

Why cancel? The array keeps the extra capacity. On `Reserved`, the caller can append `width` more words even if the pool has no free cells left. V proves this from the [ticket library's public contracts](examples/library/booking.vlib). A refused request still costs steps.

## Explore

Lean proofs connect the checker to V's abstract machine. Steps measure work on that machine. Bounds can be conservative, and resource proofs alone don't establish that an algorithm computes the right answer.

- [Language reference](docs/Language.md) · [Programming guide](docs/Guide.md) · [Resource accounting](docs/Resources.md) · [Ownership](docs/Ownership.md)
- [How V checks a library](docs/Design.md) · [Core language study and implementation record](docs/CoreLanguage.md)
- [Stream binary input](docs/Pipes.md) · [Run an indicator controller](docs/Indicator.md) · [Compile for RV32](experimental/rv32/README.md) · [Algorithms under a budget](examples/Algorithms.md) · [Online median](examples/library/median.vlib) · [Streaming Kruskal](examples/library/kruskal.vlib)
- [Gather through two readers](examples/library/gather.vlib) · [Partition two arrays in place](examples/library/split-runs.vlib)
- [Resume an encoder in a full pool](examples/library/delta-block.v) · [Search a sorted array](examples/library/search.vlib) · [Play a terminal game](docs/Guide.md#play-a-game-or-try-an-algorithm)
- [How contracts compose](docs/Modularity.md) · [Independent library trials](docs/Evaluation.md) · [Roadmap](docs/Roadmap.md)

Run `lake test` for the test suite and `bash tests/replay.sh` to reproduce the library trials. To replay the randomized word, array and [owner and pool](docs/Verification.md#meter-owner-and-pool-operations-independently) tests, use `V_TEST_SEED=123 lake test` with the seed printed by that run.
