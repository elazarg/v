# Can I change the traversal without changing the contract?

The [forward provider](provider.vlib) and [reverse provider](reverse.vlib) both passed on their first submission, as did the [client](client.v). V accepts replacement in either direction. Both implementations matched a separate reference on all 150 cases. They spent different amounts of work in 120 cases.

## Try it

Run `lake build` in the repository root, then try the following commands.

```sh
v=.lake/build/bin/v
trial=trials/12-changes
"$v" check "$trial/reverse.vlib" --against "$trial/provider.vlib" markChanges
"$v" trace-index "$trial/client.v"
tmp=$(mktemp -d)
cp "$trial/client.v" "$tmp/"
cp "$trial/reverse.vlib" "$tmp/provider.vlib"
"$v" trace-index "$tmp/client.v"
python3 -B "$trial/replay.py" "$v"
```

Watch the order of the stores on standard error. The first implementation compares and writes from left to right. The second finds the end of the common prefix, then reads and writes from right to left. Both stop at the shortest initialized length. They preserve the rest of the destination, write one for a difference and zero for a match, and return the number of differences.

| Input lengths including output | Output | Count | Body grant | Forward work | Reverse work |
| --- | --- | ---: | ---: | ---: | ---: |
| 4, 3, 2 | `[0, 1, 9, 10]` | 1 | 470 | 73 | 98 |
| 2, 2, 2 | `[0, 0]` | 0 | 320 | 66 | 84 |

The grant is `50*n + 20` for the sum of the three lengths. Each call also costs one dispatch step. Both providers require one frame and zero scratch cells. The task assumes lengths fit a word.

## How we tested

The implementing team specified the function, behavior, budget and request for two providers. A fresh Sol session could use the public documentation, examples and CLI. The task supplied no syntax brief and excluded consulting the checker source or test suite. The author saved both providers and the client before invoking V on them. The three files here preserve those bytes, with the forward implementation stored once at the client's import path.

The first run used revision `398faabb7d8bfae3798eb1cf639ee645ef1041cf` and executable SHA-256 `c66800c8ae63c7089db9902eba38fcf56c8f61de495f89ad2a7648d160a87793`. No compiler fixes or source edits were required. The author found two unclear points about comparisons and consecutive passes. The [reference](../../docs/Language.md#fixed-edits-with-readers) now explains both, and the CLI makes zero scratch visible.

The [replay](replay.py) exercises the two original calls, then tests all 125 triples of lengths from zero to four with fixed word patterns and 25 cases where one handle supplies both readers. It checks the count, output including untouched suffix, reader contents, capacities, work, refunds and cleanup. It checks both directions of substitution independently of the data comparisons. As a control, V also accepts a provider that simply returns zero. It misses required writes in all 80 cases with a nonempty common prefix.

This was an AI authoring exercise on a project-selected task. It tests whether one author could use the documentation. It does not establish human usability or prove the algorithm correct.

## Follow-up mutation test

The replay also tests a temporary copy of the forward provider with `leftValue != rightValue` replaced by `(leftValue - rightValue) % 2`. V accepts the resource comparison. The mutation passes all 150 original data checks because every unequal pair compared there has opposite parity. For left `[5]` and right `[7]`, it writes zero and returns zero. Both answers should be one.

This separate run adds that example, a case with zero and the largest 32-bit word, and 64 cases generated with Python's `Random(0xC0FFEE)`. Each triple of lengths from one to four gets fresh 32-bit words, with some positions deliberately made equal. Both providers pass all 66 cases. The mutation fails 27. The replay checks the flags and count against both the expected parity behavior and the original specification, so a changed work bill alone cannot expose the bug in this test.
