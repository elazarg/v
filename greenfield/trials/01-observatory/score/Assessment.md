# First submission passes

All 105 checks in `score/first.txt` met their expected outcomes. Scorer, provider and submission hashes matched. Both intended libraries passed portable admission and exact drop verification on the public case and 22 hidden cases with the author's single budget of 3,072 steps, 1,536 cells and one frame.

## Manual review

The bare pool has the required import and input block. Each wave starts and finishes even when empty. Three probes visit exactly the present requests, including zeros. The client records the first remaining mask before OR with the disjoint release and passes the same history into wave two. Under the intended behavior, one appended award per request gives at most six entries. Six probes count every zero without overflow. The client drops the unchanged inputs, awards and report in order and releases every saved word.

The calculation is sound. Six input words, three report words and at most six words of growth fit the size bound of 32 even with seven owner cells counted. The four transitions and six possible assignments cost at most 2,184 steps with dispatch. Nine client pushes and all remaining operations including argument reads, probes and cleanup add at most 315 and 75 steps respectively. Charging each call its entire retained peak and each push a fresh block gives 664 + 576 + 7 = 1,247 cells. Sequential calls share one frame.

All four predicted arrays match the oracle for every funded pool on the public case, including awards `[1,4,0,2,16,8]` and report `[2147483664,2147483648,1]`. The predicted zero live cells, outstanding frames and pending obligations are correct. The author distinguishes resource and spare guarantees from data correctness.

## Controls and scope

All six directional comparisons passed. Both intended libraries rejected the changed miss count and the zero-frame limit for the expected reasons. The faulty provider passed portable admission but failed the intended observation at 1,536 cells. Its actual report `[2147483648,0,3]` and divergent awards matched the separately predicted faulty sequence throughout the tested pool range.

The fixtures cover every pair of list lengths and sample the 32-bit values. Exact verification covers all pool sizes from 1,536 upward for each fixture. The general client argument assumes the stated assignment behavior. This trial does not establish that either provider implements it for all inputs.
