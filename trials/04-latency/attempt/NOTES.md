# Latency review client

The first run of `kit/v check` succeeded on the first worked example. There was no compiler diagnostic or workaround. The client uses the public assumption that a successful `largest` call into an empty array returns exactly the requested prefix in descending order. The pool computes the requested rank and skips both calls if it is zero. On success the report helper scans to the last selected word, then emits qualifying indices from the unchanged source in acquisition order.

The pool can pay the full published grant without using a success refund. The report helper reserves at most `19 + 16*rank + 27*n` steps. Loading takes at most `4*n` steps and remaining pool commands take at most 30. The shortlist allocates at most `n` cells for its empty destination. While emitting the report, the measurements have capacity below `2*n`, and a report resize keeps at most `3*n` old and new capacity cells live together. These capacities, headers and scalar cells fit the declared ceiling. Both calls therefore have enough storage, and an unexpected allocation refusal would fail pool checking. The calls use frames sequentially, with a maximum of three.

The supplied checker and tracer passed 97 cases, including all three worked examples, every input length, ties, zero rank, unsigned Word boundaries and report resizes. The tests checked output values, output drops, cleanup, the shortlist call count and grant, and pool resource use.

Sources used are `public/API.md`, `public/harness.md`, `public/task.md`, `kit/README.md`, and `kit/docs/Resources.md`. The ownership and resource flow documents were consulted. No assumptions beyond the public materials were needed.
