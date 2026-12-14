# Print queue admission

The client keeps the requested declaration and calls the public `stage` exactly once before editing any array. It uses the returned position to choose the decision, and the difference in backlog lengths to count transferred words. The prefix shift uses two reversals and a shrinking prefix. Slot zero carries an index into a fixed-length helper, and the helper leaves the fetched word there for the next iteration. The original word from slot zero stays in the caller's frame until its turn. The final trim removes the now-unused suffix. The first matching permit is spent in one forward scan.

## First errors

- The first shift attempt put a checked index inside a counted loop. V reported `expected an indexed loop statement or '}', found 'if'`. The shrinking-prefix loop supports the needed checked access through its fixed helper.
- The first integrated check reported `grant: cannot prove 264*capacity + 8589934790 ≤ 300*capacity + 512 by coefficient comparison`. After finishing the permit update, the coefficient is 276.
- The excess constant includes two instances of the maximum word, 4,294,967,295. Each is a dynamic trim width. The small example `own fn probe(array, word width) returns patch prove { grant <= capacity + 4; } { trim width; }` reports `cannot prove width + 3 ≤ capacity + 4 by coefficient comparison`. Even a trim of a local bound to `min(4294967295, len(self))` infers a grant of 4,294,967,302. The checker does not use the array length in that trim estimate. A trim rejects counts larger than the initialized length in two steps, so its actual successful cost grows only with the initialized length.

## Verification and limitations

The submitted file fails `./v check work/client.vlib` at the requested grant proof. A temporary test copy changed only the grant ceiling to `300*capacity + 9000000000`. That copy verified zero-free-cell progress, the extra-cell limit, and the frame limit. Its inferred peak was `capacity` and its inferred depth was four frames.

In that test copy, the four-call zero-free-cell schedule from the specification produced the expected final arrays. Another 101 test cases checked all six tags, returned words, capacities, grant and refund accounting, and cleanup. They covered allocation just below and at the required replacement size, u32 boundary values, and randomized queue and permit contents. Each concrete call stayed within the requested grant in those tests.

The shift uses a word-sized array-length snapshot to compute source indices. It is limited to initialized lengths of at most 4,294,967,295 for arrays that undergo a prefix removal. The saturated backlog lengths used to compute the staged count are valid independently of that limit. An append can occur only if the backlog starts below the word-sized staging limit, and its new length is then also at most that limit.
