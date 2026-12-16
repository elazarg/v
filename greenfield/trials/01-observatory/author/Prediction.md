# Observatory sign-ups

budget 3072 1536 1

## Uniform bound

The two input lists have at most six words in total. The report adds
three, and six assigns can add at most six more. Start and finish have
zero growth. Even allowing one extra unit for each of four array owners
and three saved words gives 22, so use 32 for every logical size bound.

- Four start or finish calls and up to six assigns cost at most
  4 × 33 + 6 × 342 = 2184 steps including dispatch. All calls are
  sequential, each returning its one frame before the next call.
- Each client push costs at most 1 + 2 + 32 steps including its operand
  and any copy. Nine pushes cost at most 315. Allow 4 steps for array
  creation, 6 for initialized words, 4 for the release update, 12 for
  scheduled visits, 6 for assign arguments, 6 × 6 for counting misses,
  and 7 for all drops. This gives 2184 + 315 + 75 = 2574 steps.
- Count every call's entire extra cell peak as retained, giving
  4 × 64 + 6 × 68 = 664 cells. For a full client array, capacity equals
  length and doubling needs at most 64 new cells while the old block
  is live. Counting every new block without reclaiming any and adding
  all owner cells gives at most 664 + 9 × 64 + 7 = 1247 cells.

## Supplied input

Advance awards consume masks 1 and 4. The third request misses, leaving
2147483664 before release. Adding 10 makes 2147483674 available.
Walk-ins consume 2, 16 and 8 in that order, leaving only the high bit.

For every pool of at least 1536 cells with the intended behavior, the
complete drop sequence is

```text
[21,5,8]
[14,2147483664,8]
[1,4,0,2,16,8]
[2147483664,2147483648,1]
```

Final live cells, outstanding frames and pending obligations are all zero.
Portable admission covers resources across conforming implementations.
The spare-capacity clauses constrain storage. Neither establishes the
award values, mask updates or drop history. Checking the entire sequence
against these arrays should reject a provider that delivers incorrect
data even if it passes portable admission.
