# Label press prediction

budget 128 40 2

## Portable budget

The pool starts empty, so the common entry terms s and 2*s vanish.
Four pushes and at most three resumes give n = 4 + 3*2 = 10.
Load and unload have zero growth. All public step polynomials after
the entry term are constant here.

| Work, taking the larger arm at each branch | Steps |
| --- | ---: |
| Two arrays and two initialized saved words | 2 + 2*2 = 6 |
| Four pushes including three literals and the final serial read | 4*5 = 20 |
| Load and unload, dispatch included | 1 + 1 = 2 |
| Two visits including their scheduling, both resumes and both argument reads | 2*(1 + 19 + 1) = 42 |
| Both possible retry updates, each with set, read, literal and addition | 2*4 = 8 |
| Read and test retry, then test the public offer | 2 + 4 = 6 |
| Retry resume and its argument read | 19 + 1 = 20 |
| Tag matches and four owner drops | 0 + 4 = 4 |

This totals 108 steps, rounded up to 128. Charge four initial owners
and three cells per initial push for 13 cells. Keep the full six extra
cells per resume, reaching 25 after the loop. Credit only one cell for
dropping the manifest, add six for the possible retry, then three for
the last push. The peak is 33, rounded up to 40. The last three drops
each reduce the portable count by one. Load and unload add zero cells.
The calls are sequential, so their frame maximum is max(1,2,1) = 2.

After one pair the press has logical size s = 1 + 2 = 3, since the
serial contributes zero. The isolated resume price is 3 + 19 = 22
steps, 2*3 + 6 = 12 additional cells and 2 frames. The argument and
the test are separate. The test compares prices without holding cells
or examining the free balance.

## Intended providers at every size of 40 cells or more

The drops are [3,4] and [90,12,12,15,15,19], in that order.

The manifest occupies three cells, the tape two and the saved words
two. The first new block needs max(1+2,2*1) = 3 cells with at least
33 free. Releasing the old block leaves nine live cells. The second
new block needs max(3+2,2*3) = 6 with at least 31 free. Both succeed.
The printed serials are 12 and 15, advancing by 3 and 4 respectively.
Retry stays zero. The next serial 19 uses the last slot of capacity six.

## Intended providers at exactly 12 cells, 128 steps and 2 frames

The drops are [3,4] and [90,12,12,15,15,20], in that order.

Initially five cells are free. The three-cell block fits, so the
press prints 12 twice and advances to 15. After releasing the old
one-cell block there are three free cells. The six-cell block for
stride 4 falls short by three because the old block is still live.
The refused reservation primitive requires a grant of 2 + 2 + 3 = 7
steps and debits 2. The press keeps serial 15 and length three.
The client saves 4 + 1 = 5 for retry.

Dropping the manifest frees three cells, bringing the free count to
six. The price test passes at equality on all three limits. The new
six-cell block now fits exactly. Printing 15 twice advances by 5 to
20. The old three-cell block is released. Unloading preserves the
tape and next serial, and appending 20 needs no new block.

## Completion and scope

Both traces end with zero live cells, zero outstanding frames and zero
pending obligations. Portable admission covers the budget at 40 cells
and up for conforming implementations across all branches. The public
measures and tags leave the printed data unspecified. The exact drops
rely on the stated provider behavior and are subject to the linked
header check. A compatible provider could change the words and fail
that check. The 12-cell trace relies separately on the intended
providers and lies outside the header guarantee.
