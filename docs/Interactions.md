# How V features compose

V checks what a caller must supply, what a callee can change, and what comes back on each exit. Resource estimates may be conservative. The meaning of a successful return, a refused allocation or a moved owner must hold even when the only available estimate is a worst-case bound.

## Follow one call

The [alert library](../examples/library/window.vlib) borrows a log to count alerts and uses the result to decide whether to edit the same log.

```v
own fn acknowledgeOpeningWindow(array, word count) returns array
prove { grant <= 15*count + 15, extra_cells <= 0, frames <= 2; } {
  borrow countOpeningAlerts(count) into alerts;
  if alerts == 0 {} else {
    borrow acknowledgeOpeningAlerts(count);
  }
}
```

1. The [pool](../examples/library/window.v) moves the log into the call. It supplies a word by value. With `count = 2`, the call needs 45 credits.
2. The first helper gets exclusive access to the array for the duration of its call. Its scan reads the visit limit once. The returned word belongs to the owning function's frame. The loan has ended, so the second helper can borrow the same array.
3. The empty arm passes the array through. The other arm acknowledges alerts in the same window. Both arms return one array, and neither can grow it. The pool binds the returned owner under a new name.

The resource proof covers both arms. The [executable check](../tests/limited.py) also verifies the contents, including an alert outside the window. A resource contract alone would allow many different updates.

## Which rules apply when?

| Question | When V answers it | Consequence |
| --- | --- | --- |
| Is this call well formed? | When linking, including skipped pool branches | The target, argument and result shapes, literal ranges and alias rules must agree. |
| Can the library meet its promises? | When checking the definition, including unused functions and all match arms | Every advertised grant, bound or exit guarantee needs evidence. An inconclusive proof can reject a sound program. |
| Does this pool have the right handles and funding? | During preflight of the selected path through a closed pool | A missing live handle, insufficient steps or too few frames is an error. A recovery arm cannot catch it. |
| What happened to the resources? | At the operation's exit | Charge work, account for held credits and retained storage, and release the unused balance. A later call can use the refund available at its boundary. |

For example, `let (a, b) = call exchange(a, b);` can reuse both names because transfer consumes the inputs before binding outputs. An input pair `(a, a)` or an output pair `(b, b)` is invalid even in a skipped fallback. Whether a distinct `a` is live depends on the selected path. A stream can read the same array twice through shared inputs. Its mutable destination must be distinct from both. [Owner tests](../tests/owner_alias.py) and [stream tests](../tests/word_scope.py) exercise these differences.

## What crosses each boundary?

| Boundary | What the caller supplies | What it gets back |
| --- | --- | --- |
| Pool to array `fn` | One exclusive array, optional shared readers, words by value | The loans end. Success may carry a word. Refusal preserves the destination and has no result word. |
| Array helper to array helper | The current destination and evaluated word arguments | Fixed helpers can run after edits. Propagating a possible refusal requires an unchanged destination on that exit. |
| `own fn` to array helper via `borrow` | The required array or product of owners | A fixed loan returns its array and can bind a word. Supported stream and report loans return owners inside an exhaustive result. |
| Owning call | A linear input shape and word operands | The declared output shape, possibly a named exit carrying owners and obligations. A caller must account for every component. |
| Pool to job | A slot and a private step balance for a register worker | Dispatch or cancellation releases the slot. Reserving a slot supplies no work credits by itself. |

[Terminals](Terminal.md) use the register language and check each handler against a fresh budget. Pools describe finite schedules. An owning library can encode suspension by returning a private state and consuming it on a later call. V has no general operation to suspend an arbitrary call stack. See the [telemetry implementation](../trials/06-telemetry/development/README.md).

## Words and declarations

Put imports first. A pool or library can then interleave types, owning functions, array functions and stream contracts. Pool operations follow the declarations. Define dependencies first within each family. Array helpers are checked before owning bodies, so an owning function can borrow a helper written on either side of it. This ordering keeps the call graph acyclic.

Array word parameters are private copies. A `let` or a `state` field adds a mutable word to the frame, initialized in declaration order. Grouping words under a name adds no allocation. A scan item, search variable or index cursor cannot hide an array, a word or a group of fields. A visit limit may read a field such as `scan.count`. Changing it inside the loop affects subsequent reads of that word and leaves the current scan's endpoint fixed.

A stream's leading guard can also read a field. If it needs the private frame, V initializes that frame before the tests. The caller can rely on the published ceiling. A private index cannot be used as a public argument position. A capped append contract names an incoming word and requires evidence about preallocation and refusal. A two-reader report loan requires a write on every success. An early return can skip that write, so a guarded report can be called directly but cannot supply that loan.

## Failure, work and estimates

An ordinary `return` succeeds, preserving writes so far. A failed `try reserve` or propagated `try call` selects refusal. The [borrowed update](../examples/borrow.v) spends two steps on a refused resize plus one on invocation. The caller can drop scratch storage and retry with the remaining credits. Refusing an allocation does not undo the work of checking it.

A call must be funded before entry. A more precise estimate can admit additional callers. It does not change the operation's charge once admitted under the same execution rules. For example, testing a parameter or its initialized copy can yield different reservations. Both versions of an ordinary emitting stream pay once for initialization on refusal and twice on successful planning and writing. [Tests](../tests/word_scope.py) compare charges, exits and contents separately from reservations.

Inside an owning function, `call` can use facts about the linked provider. [`call contract`](Modularity.md) limits the proof to advertised guarantees. Exchanging providers may change actual work, returned data and the path a closed pool takes. A promise about available space on one owner belongs to that owner. An aggregate cell count cannot establish it. See [resource flow](ResourceFlow.md), [funding](Funding.md) and [ownership](Ownership.md).
