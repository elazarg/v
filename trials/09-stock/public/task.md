# Allocate-free stock transfers

A warehouse controller keeps stock counts for two locations in separate buffers. A word at index `sku` counts units of that SKU at that location. Implement a reusable V library that takes ownership of both buffers while transfers are in progress. The controller must be able to operate several independent pairs and recover both buffers for subsequent processing.

## Interface

Export these V signatures. Choose the private constructor and representation of the opaque `StockPair` linear type. The function bodies and proof blocks are omitted here.

```v
exits StockMove {
  Moved(StockPair);
  Missing(StockPair);
  Insufficient(StockPair);
  Overflow(StockPair);
}

own fn stockOpen(array, array) returns StockPair
own fn stockMove(StockPair, word sku, word amount, word reverse) returns StockMove
own fn stockClose(StockPair) returns (array, array)
```

`stockOpen` consumes two distinct array owners in left, right order. It accepts arbitrary initialized lengths, capacities and word contents. `stockClose` consumes the pair and returns the left and right buffers in that order, with all accepted updates. The caller can pass the pair from any `stockMove` result to another move or close it. The caller can also close a newly opened pair.

Every scalar argument may be any unsigned 32-bit word. Direction is left to right when `reverse == 0` and right to left otherwise. Treat all results below as unsigned values and use mathematical arithmetic in the rules. Evaluate the tests in this order.

1. If `sku` is outside the initialized prefix of either buffer, return `Missing`.
2. If the source count at `sku` is less than `amount`, return `Insufficient`.
3. If the destination count at `sku` plus `amount` would exceed 4,294,967,295, return `Overflow`.
4. Otherwise subtract `amount` from the source count and add it to the destination count. Return `Moved`.

On a refusal both buffers keep all their words. On a successful move only the two words at `sku` may change. A zero transfer succeeds at any SKU present in both buffers, including when a count is zero or at the word maximum. It still returns `Missing` if either SKU is absent. Each move preserves the combined count at every SKU present in both buffers, even where that combined count exceeds one word. Every function preserves the original initialized length and allocated capacity of each buffer individually.

## Checked budgets

These ceilings apply to each library call, including its dispatch. Submit V-checked proof clauses for the three quantities or an equally strong checked summary for the exact public entry points. The caps apply uniformly to every legal call and include all library helpers.

| Operation | Liquid step grant | Peak extra cells | Frames |
| --- | ---: | ---: | ---: |
| `stockOpen` | 16 | 0 | 4 |
| `stockMove`, every exit | 256 | 0 | 4 |
| `stockClose` | 16 | 0 | 4 |

Client-side input setup, match dispatch and output inspection lie outside the per-call ceilings. A caller with no free cells must still be able to open, make moves in either direction and close. Closing and dropping the two resulting arrays must let the client finish with no live handles or held credits.

## Examples

- Open left `[9, 2]` and right `[1, 4]`. Move SKU 0 by 5 with direction 0 and get `Moved`. Pass the resulting pair to a move of SKU 0 by 4 with direction 1 and get `Moved`. Close to left `[8, 2]` and right `[2, 4]`.
- Open left `[3, 9]` and right `[4294967295]`. Move SKU 0 by 1 with direction 0 and get `Overflow`. Move SKU 1 by 0 with direction 0 and get `Missing`. Move SKU 0 by 4 with direction 0 and get `Insufficient`. Closing gives the two original buffers.

## Evaluation

Submit one V library file. Evaluation uses separately written pool clients with the interface above. Cases include sequences on one pair and interleaved operations on distinct pairs. They exercise different lengths or capacities, large unsigned words, both directions and continued use after each exit. All behavior tests receive generous funding.

- **10 points** for the exact public interface, including opaque state and the published exit row, when the library checks.
- **60 points** proportional to complete case passes. Each case must match every move's exit and the final arrays, including their individual lengths and capacities. A case also checks ownership cleanup. Ownership can be tested by closing after a prefix of a sequence.
- **30 points** for resources, ten per table row. Each row gives three points for its checked grant cap, three for its checked extra-cell cap and two for its checked frame cap. The last two points require correct operation at zero free cells in the pool budget tests for that row. Those tests provide ample steps for setup and observation, and admit each selected library call with its listed grant and frame ceilings. Resource credit requires a callable operation meeting its row's behavior in the budget tests.

The budgets are ceilings. Evaluation does not require a particular exact inferred bound, actual charge, refund or implementation strategy.
