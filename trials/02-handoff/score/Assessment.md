# First submission passes

The frozen checker, guides, design, scorer and submission hashes all
matched. [The first run](first.txt) passed all 26 automatic checks.
The unchanged [client](../author/client.v) and [prediction](../author/Prediction.md)
also pass manual review.

## Source and budget

The sole import and pool header match the brief and the prediction.
The client builds the two arrays and two saved words as specified.
Each of the two manifest visits passes the actual stride and keeps
the successor on either exit. Only a refusal changes the retry word,
setting it to the current stride plus one. The client drops the manifest
before testing the retry word and the offer. Both skipped paths and both
retry exits reach cancellation with a live press. It appends the returned
serial, drops the returned tape and releases both saved words.

Four pushes and three possible resumes give growth 10. Setup, pushes,
load and cancellation cost 6 + 20 + 2 steps. The loop costs at most
42 for visits, calls and arguments plus 8 for updates. Both tests and
the retry cost 6 + 20. Matches are free and drops cost 4. This gives
108 steps. Retaining all advertised extra cells gives a peak of
13 + 12 − 1 + 6 + 3 = 33. Sequential calls reuse two frames.

| Resource | Hand and portable estimates | Submitted | Submitted / portable |
| --- | ---: | ---: | ---: |
| Steps | 108 | 128 | 1.1852 |
| Cells | 33 | 40 | 1.2121 |
| Frames | 2 | 2 | 1.0000 |

## Delivery and control

Both intended providers verify the drops `[3,4]` and
`[90,12,12,15,15,19]` at every size from 40 cells up. Both directions
of relinking preserve the promise. At exactly 12 cells both traces give
`[3,4]` and `[90,12,12,15,15,20]`, as predicted.

The first block takes three of five free cells and releases one. The next
needs six with only three free. The refusal requires a seven-step grant
and debits two. Returning the manifest frees three cells. At size three
the public quote is 22 steps, 12 additional cells and two frames, exactly
the literals tested. The test compares that quote with the offer. The
actual retry needs only the six free cells and advances by five. Both
runs end with zero live cells, outstanding frames and pending obligations.

All three interfaces match and all six directed comparisons pass. The
faulty provider passes portable admission. Both relinks to it and explicit
verification reject the intended data at 40 cells. The manifest and its
incorrect tape `[90,15,15,19,19,19]` verify from 40 cells upward. The
author correctly separates the portable budget and declared facts from
the delivery of specific words. The 12-cell result concerns the two
intended providers outside the header promise.
