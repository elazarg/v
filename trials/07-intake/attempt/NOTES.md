# Offline parcel intake submission

## Implemented

`stageBatch` follows all three attempts and returns primary followed by overflow. Dividing each requested count by two and testing for zero selects the width clamp. The two failed attempts trigger a primary retry only when the clamped fallback width is smaller. Each call consumes both arrays from the preceding attempt. After Ready, two one-word reservations and fills use the two spare slots guaranteed by the public provider contract. Both reservations therefore succeed in place, with no additional slots or array headers.

`finishBatch` checks the primary tail first and the overflow tail if the primary has no pending marker. Each nonempty tail read visits one element and breaks. Empty arrays provide no pending marker. The no-pending path returns both arrays in their original order with contents and allocations preserved.

## Diagnostics and remaining work

The first checker diagnostic was `expected ';', found '('` at `word width = max(2, target);`. The supported division and zero test gave the same width clamp.

I found no admitted operation for removing the last two words while retaining the buffer. Owned `pop`, `truncate`, `shrink` and `trim` were rejected as statements. The borrowed array parser also rejected `pop` and `truncate`. Owned `take` requires a leading owned scalar cell, independent of the array data. A single-array routine that can append through `try reserve` and `push` was accepted as a borrowed function declaration but rejected at the owned borrowing site because its length may change. The tested `repeat` and `for` forms were rejected in an owned body, and `fill` accepts one word operand, so I did not establish a variable-value append loop for ticket emission.

For a staged queue, the submitted finish function returns the pending pair intact. It therefore does not implement cleanup, the zero-count transition, ticket emission and wrapping, or deferred filing. I kept the provider calls at the widths and owner order given in the spec for every implemented branch.

## Checks

`kit/v check attempt/client.vlib` passed. All seven supplied `stage-*.v` smoke clients passed `kit/v trace`. Their traces cover primary Ready, overflow Ready, primary retry Ready, refusal of all three attempts, equal effective widths after two refusals, the width clamp with a nonempty prefix, and a clamped final retry with parcel 2,147,483,647 and target 4096. The all-Full case also invokes finish on the resulting queues with no pending marker and confirms their words and capacities are preserved.
