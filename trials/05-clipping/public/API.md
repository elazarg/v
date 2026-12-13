# Shortlist API

Use `use "shortlist.vlib";` in your pool before local functions. The CLI will find it in the experiment directory. Only the following two library functions are available to your client.

```v
contract fn smallest(mut array dst, array values, word k)
  steps at_most 77*n*n + 113*n + 7 frames 3
  append capped k on full steps at_most 3 = nsmallest;

contract fn largest(mut array dst, array values, word k)
  steps at_most 77*n*n + 113*n + 7 frames 3
  append capped k on full steps at_most 3 = nlargest;
```

For an empty destination, smallest returns the smallest min(k,n) words in ascending order, largest returns the largest min(k,n) words in descending order, with duplicates. The source is unchanged. Those are functional promises. The proof covers an interval for growth, the exact capacity and allocation decision, refusal preserving the owner, steps and frames. An empty output needs min(k,n) free cells. Pool steps are the grant plus a separate call tick. No success refund can be assumed. See Resources.md for details. No ordering promise for a preloaded destination.
