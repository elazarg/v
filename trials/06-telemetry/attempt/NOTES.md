# Trial 06 submission

## Primary result

The primary library passes the compiler and returns the specified array for every input and command prefix. It stays within the numeric limits on the task domain. It is partial because a normal or gap tick can read the previous two consumed slots in addition to the current slot. For example, the last tick on readings `[9, 6, 2]` with commands `[9, 6, 3]` loads slot 2 to classify it and slots 1 and 0 to retain the confirmed mark on slot 1. The task permits the first load only.

### First diagnostic and workaround

I first tried to get a borrowed array function's scalar return into the owning block.

```v
own fn borrowResult(array) returns array {
  borrow firstValue() into value;
}
fn firstValue(mut array data) returns word steps infer {
  for x in data { return x; }
  return 0;
}
```

The checker reported `line 2: expected ';', found 'into'`. The documented unary loan returns the array and discards the scalar. Owner word bindings can read a visible array's length. I did not find a way to use a reading to select a persistent owner tag through these general operations. The primary workaround saves the position in a nominal tag and temporarily leaves high-bit marks in the array itself.

A checked descent starts at index zero. The helper probes an expression of the form `2*root + position` and unconditionally breaks on its first visit, making the probe effectively an absolute index. Using arithmetic directly as an access address, such as `load data[current - 1] into prev;`, gave `a path address must be the cursor or a name bound by 'if index'`. The helper uses an additional checked name for each predecessor it needs.

### Invariant and cleanup

In `AtK`, exactly the first K readings have been consumed. Their low 31 bits hold the original readings. Consumed high readings carry the high bit, except singletons that have already ended. The unread suffix retains its original words. A high next reading is marked immediately. After a normal or gap reading, only a tentative mark on the immediate predecessor can need clearing. The presence of a mark immediately before that predecessor means both belonged to a confirmed run. Any mark cleared earlier was isolated and cannot have supported a neighboring mark.

When there is no unread slot, the next call preserves the tag and array. Closing uses the same singleton check on the final consumed slot and its predecessor. It leaves an unused or empty array alone. The array keeps its length, order and allocation. No extra owner, allocation or reservation survives a call, and dropping the returned array leaves zero live cells and zero held credits.

### Work and test results

Open wraps once. Tick performs a length test and at most one borrowed call, whose descent takes at most one visit. Close uses either one such descent or a fixed-address counted loop with at most two visits in the allowed input range. It accesses just the final two consumed locations. Only the documented length bound of 32 is used to enumerate positions. The program makes no assumptions about values, thresholds or command prefixes.

| Call | Maximum grant on the task domain | Extra cells | Live frames |
| --- | ---: | ---: | ---: |
| Open | 2 | 0 | 1 |
| Tick | 253 | 0 | 2 |
| Close | 124 | 0 | 2 |

The concrete tick quote is bounded by the helper's `39*bits(n) + 8` and 11 steps for the enclosing operations. For close at lengths below 16, the largest helper quote is `27*bits(n) + 6` and enclosing operations use at most 10 more steps. For longer inputs, the counted loop's helper quote is at most `n + 7`. The special one-reading cleanup quotes at most `8*bits(n) + 4` before its enclosing operations. The symbolic ownership report gives broader, capacity-based bounds because the library accepts a generic array type.

I ran `kit/v check` and checked 320 pool traces against an independent expected-output calculation. Coverage included both worked examples, all input lengths, 0 through 64 commands, empty and exhausted sessions, gap boundaries and the maximum reading value. The traces reached the table's grant maxima and their array drops released the final cells.

## Built-in walk comparison

The walk keeps its position in one cell with one held cleanup credit. A tick marks the next reading only when its original value is at least the command. A gap command is greater than every unconsumed original reading. Exhaustion and cancellation return the array and release the walk's cell and credit. The advance expression provides no scalar or classification result to the owning block. A probe using `advance reading = reading into received;` reported `expected ';', found 'into'`.

The comparison handles zero or one consumed reading directly. For longer prefixes, close visits the positions to clear isolated marks, so it violates both the no-scan rule and the 128-credit close limit. The temporary isolated markers do not change the final result. Clearing one cannot change another marked reading's qualification because it had no marked neighbor. The same 320 tests matched their expected arrays. The maximum observed grants were 5, 16 and 1,746. The checker reports at most three frames. Open uses at most one extra cell and the other calls acquire no new cells. With a walk-start refusal, the comparison returns the unedited array.

Adding `prove { grant <= 128; }` to the comparison's `closeSession` produced `cannot prove 1255*capacity + 1546 ≤ 128 by coefficient comparison`.

## Documents used

I used `public/harness.md`, `public/task.md`, `kit/README.md`, and `kit/docs/{Ownership,Resources,ResourceFlow}.md`.
