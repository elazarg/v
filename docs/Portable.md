# Predict a portable pool budget by hand

Use `v interface LIBRARY` to get the public prices. This worksheet covers
a pool built from named procedure calls and basic owner operations. It
predicts the estimate from `v portable`. For a particular execution use
the [gate prices](Prices.md) and the chosen provider's behavior.

## Read one procedure price

Suppose a procedure advertises the following price.

```text
steps<=s+(2*n + 7) cells<=2*s+3 frames<=2 n=s+1
```

A caller pricing that procedure **in isolation** at logical input size
`s` uses the whole line, with `n = s+1`. Its dispatch and nested frames
are already included. Add the cost of expressions passed as word arguments.

When composing the **whole pool**, use the four contributions below.
The checker pays the entry terms `s` and `2*s` once for the enclosing
program, which starts empty. Array potential and released capacity are
accounted for in that rule. There is no separate charge of those two
terms at each call.

| Contribution | Read from the example |
| --- | --- |
| Growth | 1, the additive term in `n=s+1` |
| Steps | `2*n + 7`, with the same whole-pool `n` for every call |
| Cells | 3 extra cells, conservatively kept by the caller |
| Frames | 2 during the call, returned on exit |

The same calculation applies to `resume` and `cancel` via the methods
declared on the handle. `if fits` uses the isolated price at the current
handle size. It charges four steps for the test itself.

## Compose the whole pool

First add growth along each sequence, take the larger growth across a
branch and multiply by the visit count for a loop. This gives the
whole-pool `n`. Then compute the other columns. An expression costs one
step per literal, read or ordinary operator.

| Operation | Growth | Steps | Change in charged cells |
| --- | ---: | ---: | ---: |
| Create array | 0 | 1 | +1 |
| Create saved word | 0 | 1 plus initializer | +1 |
| Set saved word | 0 | 1 plus expression | 0 |
| Push | 1 | 4 plus value expression | +3 |
| Drop array or saved word | 0 | 1 | −1 |
| Pack, unpack, inject, match a tag | 0 | 0 | 0 |
| Issue a literal width w | w | 2 + 3w | +3w |
| Fill a ticket | 0 | value expression | 0 |
| Cancel a ticket directly | 0 | 0 | 0 |
| Procedure or method | public growth | public step polynomial plus word arguments | public cell constant |

Add steps along a sequence. Track a running cell count starting at zero
and remember its highest value. At a branch, compute the peak and final
count for each arm. Keep the larger peak and continue with the larger
final count, even if they come from different arms. Take the
larger step cost and frame depth independently. Both arms count even if
one is impossible on the example input. A counted repeat costs one extra
step per scheduled visit. Sequential calls reuse their frames.

## Check a calculation

In [the stack example](../examples/stack.v), three pushes and one unit
of procedure growth give `n = 4`. The three procedures in
`v interface examples/lib/stack-replace.vlib` contribute 1, 17 and 1
steps, plus one step for the argument 31. They add three cells in total.
The two array creations cost two steps. The initialized saved word costs
two. Pushes cost fifteen and drops cost three. Thus the step bound is
42. The charged cell count reaches 11 at the exchange, drops to 10,
then reaches 14 after the final push. The deepest call needs two frames.

```sh
.lake/build/bin/v portable examples/stack.v 42 14 2
```

The linked implementation also verifies the pool's delivery promise at
35 steps, 4 cells and 2 frames. That smaller allowance relies on the
actual selected code and execution paths. The portable result permits
any conforming procedure implementations and guarantees admission.
