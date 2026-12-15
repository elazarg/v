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

## Try it

With [Lean 4.36.0](lean-toolchain) and Lake installed, run these from the repository root.

```sh
lake build
lake exe v explore examples/library/ingest.v --cells 8,9,11
lake exe v check examples/library/codec.vlib
```

[Follow one request from refusal to retry](examples/README.md). With eight cells and eleven cells the program spends exactly 46 steps. Only the larger pool delivers the sample. With nine cells, retrying works and costs nine extra steps.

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
- [Stream binary input](docs/Pipes.md) · [Run an indicator controller](docs/Indicator.md) · [Compile for RV32](experimental/rv32/README.md) · [Algorithms under a budget](examples/Algorithms.md) · [Online median](examples/library/median.vlib) · [Streaming Kruskal](examples/library/kruskal.vlib)
- [Gather through two readers](examples/library/gather.vlib) · [Partition two arrays in place](examples/library/split-runs.vlib)
- [Resume an encoder in a full pool](examples/library/delta-block.v) · [Search a sorted array](examples/library/search.vlib) · [Play a terminal game](docs/Guide.md#play-a-game-or-try-an-algorithm)
- [How contracts compose](docs/Modularity.md) · [Independent library trials](docs/Evaluation.md) · [Roadmap](docs/Roadmap.md)

Run `lake test` for the test suite and `bash tests/replay.sh` to reproduce the library trials.
