# When a provider swap changes a proof

These probes use the existing [capture example](../../examples/library/variable-retry.v). They are independent of the parcel trial. Run them from the repository root with

```sh
python3 -B trials/07-intake/control.py .lake/build/bin/v
```

## A tighter budget

The original caller proves a grant of `capacity + 2*width + 20` with either implementation. The [public terms](public/interface.md) explain the constant. The provider contributes at most 14. Dispatch, the outer match, focus and the inner match add four. The [in-place retry](../../V/LinearSpare.lean) adds two plus the width.

Lower the constant to 19. The direct version still verifies, with an inferred constant of 14. The ticket version fails. The linked price can be better than the promise. A caller depending on the improvement may need recompilation or a tighter contract from its supplier.

## Equal printed receipts

[The second control](control.py) wraps the direct provider with a branch. For the first variant, N is 0. For the second, N is 1.

```v
word x = N / 2;
if x == 0 {
  // unchanged direct provider
} else {
  reorder (reference, samples) to (samples, reference);
  wrap CaptureSpace.Full;
}
```

Integer division yields zero in both versions for every input. The otherwise unreachable branch therefore preserves the behavioral promise that width zero always succeeds. With the original caller, both variants print identical checks and traces.

Now give the caller an expensive recovery path for a refusal of a zero-width request. Keep its original budget.

```v
Full {
  if width == 0 {
    first { reserve 1000; match { ready { cancel; } refused {} } }
  } else {}
}
```

Only the first variant verifies this caller. Removing the caller's proof clause makes the two guarded traces identical on the example. The [recorded result](control.json) isolates a proof difference.

The [count analysis](../../V/LinearCount.lean) can use the numerator as an upper bound on a quotient. Zero eliminates the positive branch. One leaves it possible. [Export](../../V/LinearExport.lean) limits spare facts but carries the provider's inferred paths and prices into the caller. The direct reservation's refusal implies a positive width. The extra branch lacks that implication. An overly expensive path survives despite being unreachable at runtime.

Constant folding could close this example. It would leave the general question open. A reusable proof needs to identify which facts about a callee it consumes, including any relation between an input and an exit. Here the useful fact is that Full implies a positive width. A compiler can still exploit stronger facts when linking a particular implementation. The two kinds of evidence should be distinguishable to the client author.

## With an explicit contract boundary

The [modularity regressions](../../tests/modular.py) now run these probes in both call modes. With `call contract`, both providers support the original +20 budget. Both reject +19. Both quotient variants reject the expensive fallback because the clauses say nothing about width on Full. The original direct and ticket providers can both prove `on Full implies width > 0;`. Publishing it restores the caller's proof with either implementation. The linked controls still give the original outcomes.

The [contract rules](../../docs/Modularity.md) and [intake comparison](development/README.md#checking-the-provider-boundary) explain what is gained and what precision remains unavailable.
