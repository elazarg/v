# The label press

Write a V client that prints pairs of matching labels. A manifest gives
the distance to advance the serial number after each pair. A missed
pair can be retried once after returning the manifest.

## Public behavior

Use the declarations in `Interface.txt`. Both intended providers also
satisfy these assumptions, some of which the interface cannot express.

- Loading transfers the tape and the next serial into one press. The
  tape keeps its contents and capacity. The press has logical size equal
  to the tape length and occupies the tape's storage plus one saved word.
- Each resume makes one ordinary reservation of width two on the tape.
  On success it appends two copies of the **current** serial and then
  advances the serial by the supplied stride. The left exit returns the
  updated press. On storage refusal the right exit returns the original
  press, including the same serial. The reservation is charged either way.
- Cancellation returns the current tape and next serial unchanged. There
  are no other cell allocations, reservations or drops inside these calls.
  Use the usual V rules for word arithmetic and buffer growth.

## One fixed run

Use only `use "provider.vlib";` and a single pool with a numeric budget
and an exact `delivers` clause. The scorer supplies the import.

1. Start with an array of manifest strides `[3,4]`, a tape array `[90]`,
   a saved serial `12` and one saved retry stride initialized to zero.
   Build the arrays with literal pushes. Keep just these owners and their
   successors in the pool.
2. Load the press. Traverse the manifest once in order. For each entry,
   resume the press with that stride and keep the returned press. On a
   refusal, replace the retry stride with the refused stride plus one.
   An ordinary success leaves the retry stride alone.
3. Drop the unchanged manifest. If the retry stride is nonzero, test
   `if fits resume` before trying it. Use the exact three public limits
   for a resume on a press that has printed **one pair** since loading
   this tape. Derive these literals from the interface. If it fits,
   resume once with the retry stride. Keep the press on either exit.
   Skip the retry if the test fails.
4. Cancel the press. Append the returned next serial to the returned
   tape and drop that tape. Release all remaining owners. These two
   array drops, manifest then tape, are the entire delivery.

Use the methods, returned tags and data. Do not hard-code outcomes,
inspect private state or simulate printing in the client.

## Prediction before execution

Submit `client.v` and `Prediction.md`. In the prediction include

- A line `budget S C F` with the same three integers as the pool header.
  Give a short hand calculation of a sufficient portable bound for all
  branches and conforming providers. Include growth, the possible retry,
  arguments, local operations, cells, frames and cleanup. Conservative
  rounding is fine. Show the separate calculation for the retry test.
- Both complete dropped arrays in decimal at **every size from C cells
  up** with the intended providers. Use this delivery in the header.
- A second prediction at **exactly 12 cells**, using the same S and F.
  This separate trace is outside the header promise. Give both drops and
  explain the reservation outcomes using free cells and required blocks.
  For each refusal give the reservation primitive's step grant and debit.
  No exact whole-provider cost is required.
- Final live cells, outstanding frames and pending obligations. State what
  portable admission establishes and what depends on provider behavior.

Use just this brief, the interface and the supplied guides. Only read,
edit and hash files. Do not run V, scripts, other evaluators or tests,
inspect providers or seek feedback. Freeze the first attempt in your
submission directory with

```sh
sha256sum client.v Prediction.md > FIRST.sha256
```

The scorer checks that attempt unchanged, including portable admission,
the linked header, both predictions and replacement by a compatible
provider that delivers wrong data.
