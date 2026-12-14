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
lake exe v check examples/library/codec.vlib
lake exe v trace examples/library/counter.v
```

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

The trace accounts for all 27 steps. The encoder spends 19, dispatch costs one, and the array operations cost seven. The two samples and the array header occupy three cells. Resizing briefly needs a fourth.

## What can a library promise?

A function can take ownership of an array and make a different promise on each exit. This [client](examples/library/booking.v) reserves space through a private ticket, then cancels the reservation.

```v
exits Room { Reserved(array); Full(array); }

own fn prepare(array, word width) returns Room
prove {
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

[Follow one request from refusal to retry](examples/README.md). Change the pool size and see why two runs can spend exactly the same number of steps and return different data.

Lean proofs connect the checker to V's abstract machine. Steps measure work on that machine. Bounds can be conservative, and resource proofs alone don't establish that an algorithm computes the right answer.

- [Programming guide](docs/Guide.md) · [Resource accounting](docs/Resources.md) · [Ownership](docs/Ownership.md)
- [Resume an encoder in a full pool](examples/library/delta-block.v) · [Search a sorted array](examples/library/search.vlib) · [Play a terminal game](docs/Guide.md#play-a-game-or-try-an-algorithm)
- [How contracts compose](docs/Modularity.md) · [Independent library trials](docs/Evaluation.md) · [Roadmap](docs/Roadmap.md)

Run `lake test` for the test suite and `bash tests/replay.sh` to reproduce the library trials.
