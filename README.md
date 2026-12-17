# V

[Libraries](lib/README.md) · [V libraries in Lean](docs/Lean.md) · [Research goal](docs/Goal.md) · [What each command proves](docs/Verification.md) · [Hand pricing](docs/Portable.md) · [Label press pilot](trials/02-handoff/REPORT.md)

V checks how much a program needs and what it delivers. A request for
storage can return a charged refusal. The caller keeps the original
array and can release other storage, retry, or return the unfinished
work. A pool can require an exact result across **every larger storage
allowance**, even when the path changes.

Build from the repository root with Lean 4.37. No other Lean packages
are needed. The [price table and expression grammar](docs/Prices.md)
cover helpers, kernels, streams and pools.

```sh
lake build
v=.lake/build/bin/v
"$v" explore examples/ingest.v 7
"$v" require examples/ingest.v 56 2 --drops 99 - 11,23,31
```

```text
minimum for cells>=7 draw=56 frames=2
cells=7..8 draw=49 work=49 peak=7 frames=2 drops=[[99],[42],[11,23]]
cells=9..10 draw=56 work=56 peak=9 frames=2 drops=[[99],[],[11,23,31]]
cells=11..inf draw=46 work=46 peak=11 frames=2 drops=[[99],[],[11,23,31]]
```

Seven cells suffice to return safely. Nine are needed to guarantee
delivery of sample 31 and retirement of packet 42. At eleven cells the
first attempt succeeds and saves ten steps. With a 50-step draw a larger
pool can turn an admitted call into a rejected one.

## Use a library

The [library catalogue](lib/README.md) lists the public contracts and
input assumptions. Import a file by its path relative to the caller.
For instance, [the codec client](examples/codec.v) starts with
`use "../lib/codec.vlib";`. Its in-place encoder costs at most
`9*n + 1` steps for `n` samples. Inspect the bound and run the client
with the built checker.

```sh
"$v" interface lib/codec.vlib
"$v" price lib/codec.vlib encode 8
"$v" trace examples/codec.v 1000 64 2
```

Use `v interface` to see call signatures, prices, public observations and
exit guarantees without the private representation. A [declared budget](docs/Modules.md#publishing-a-price)
can keep the same price across different implementations. The
[portable worksheet](docs/Portable.md) shows how to compose those prices.

[Sorted insertion](examples/insert.v) shows an owning procedure that
can refuse growth. When the input has spare capacity its contract
guarantees success and a result one word longer. On refusal,
[`ensures xs.right.contents == xs.contents`](docs/Postconditions.md#preserving-initialized-words)
guarantees the original words in order for every input and pool size.
A [companion Lean proof](docs/Refinement.md) checks the library source
and proves the exact result on success for every sorted input.

The [stack client](examples/lib/stack-replace.vlib) proves that a pop
from a nonempty stack makes room for the next push. It can reason
about the sealed stack through two measures and a named sequence. The
[pool](examples/stack.v) checks the values separately.

To inspect the V declarations alongside the Lean proofs for stack,
insertion, merge and [encoder progress](docs/Resumption.md#counting-funded-resumes),
run the [library law report](examples/LibraryLaws.lean)
after building. A client relying on a Lean law also needs that law proved
for the selected replacement. The [proof examples](examples/ProofCases.lean)
show how to inspect a procedure with `#v_cases` and prove its behavior
with [Lean](docs/Lean.md). See [Duet](docs/Lean.md#compose-procedure-laws) for a proof across three V files.

```sh
"$v" check lib/stack.vlib
"$v" check examples/stack.v
lake env lean examples/LibraryLaws.lean
lake env lean examples/ProofCases.lean
```

## Write and replace a library

[Telemetry](examples/telemetry.v) imports a procedure that records
nonzero samples. Its header requires all three arrays at drop, including
a report of the first logged sample and the count of missed writes.

```v
pool steps 71 cells 13 frames 2 delivers ([4,0,8,15], [4,8,15], [4,0]) {
```

```sh
"$v" check examples/telemetry.v
"$v" trace examples/telemetry.v
"$v" relink examples/telemetry.v examples/lib/record.vlib examples/lib/record-compact.vlib
```

The alternative provider saves one frame and preserves delivery. The
[sample-log experiment](docs/Log.md) also includes a provider that always
refuses and one that writes the wrong word. Both meet the published
resource limits. Relinking rejects both on the client's data promise.

The [batch library](examples/batch/README.md) demonstrates how to
promise progress. Two implementations book records and offsets in
opposite orders. A caller sees only the amounts on the sealed batch.

```v
proc reopen(Batch job) returns (array records, (pending | array) index)
    ensures index.left when job.offsets >= 2
    ensures index.left.width >= 2 {
  call abandon(job) as (records, index);
  issue index 2;
}
```

The first clause rules out refusal when the batch owns enough offset
slots. The second bounds the reservation on every success. Both hold
for every input and every free-cell allowance. A caller can use these
facts without opening the batch.

```sh
"$v" check examples/batch/recover.vlib
"$v" portable examples/batch/recover.v
"$v" require examples/batch/recover.v 26 4 --drops - 42,42
```

The portable budget covers calls to any conforming procedure provider.
The last command checks delivery using the actual implementation.

| Guide | Examples |
|---|---|
| [Named pools, linear types and procedures](docs/Pool.md) | [Preparing storage](examples/prepare.v), [transferring a ticket](examples/ticket.v), [resumable delta encoding](examples/segmented-delta.v) |
| [Resuming and cancelling suspended work](docs/Resumption.md) | [A yield that changes the next price](examples/drain.v), [proving two turns](examples/lib/drain-two.vlib), [pairing two readers](docs/Resumption.md#pair-two-readers) |
| [Procedure postconditions](docs/Postconditions.md) | [Opaque batches and guarded retries](examples/batch/recover.vlib) |
| [Portable admission](docs/Modules.md#portable-admission) | [Replacing a dependency inside a wrapper](tests/Imports.lean) |
| [Word helpers and exact result promises](docs/Scalar.md) | [Digit scores](examples/words.v) |
| [Array loans and checked positions](docs/Loan.md) | [Codec](examples/codec.v), [selection sort](examples/selection-sort.v), [edit distance](examples/distance.v) |
| [Streams, cursors and atomic writes](docs/Stream.md) | [Frame escaping](examples/framing.v), [two-reader merge](examples/merge.v), [gather](examples/gather.v) |
| [Modules and provider replacement](docs/Modules.md) | [Sample log](examples/log/client.v), [compact archive](examples/log/compact.v) |
| [Larger compositions](examples/graph/README.md) | [Kruskal](examples/graph/kruskal.v), [online median](examples/median.v), [priority queue](examples/queue.v), [journal](examples/journal.v) |
| [Structural notation for the core](docs/Source.md) | [Saved words](examples/saved.v), [booking](examples/booking.v), [repeated growth](examples/grow.v) |

## Inspect a reservation

The structural frontend makes each move explicit. It shares the typed
storage interpreter and admission rules with named pools.

```sh
log=examples/sample-log-buffered.v
"$v" trace "$log" 33 9 2
"$v" verify "$log" 33 7 2 41,52
"$v" verify "$log" 30 10 2 41,52,52,52,52
```

The trace shows the first request missing one cell. Retrying with a
smaller request appends a single 52. The last two lines of data show
the buffers as they are dropped. Both drops count toward the receipt.

```text
reserve 4 -> refused (short by 1)
reserve 1 -> ready
drop length=2 capacity=2 words=[41,52]
drop length=1 capacity=1 words=[9]
grant=33 work=33 cells=7 frames=2
```

The first verification covers **every pool with at least seven cells**.
It guarantees that the first buffer dropped starts with 41 and 52 and
that the entire program finishes within 33 steps and two frames. The
second guarantees four copies of 52 with a larger pool and a smaller draw.

Try lowering the draw or changing the saved word in a copy of the source.
These commands demonstrate two different failures.

```sh
"$v" verify "$log" 31 5 2
"$v" verify "$log" 33 7 2 41,53
```

The first finds insufficient credit at seven cells, although both five and
ten cells work. The second finds a data mismatch at seven cells. The
[language guide](docs/Source.md) describes how to write a program and how
`check`, `verify`, `run` and `trace` differ.

## A guarantee over every conforming provider

[Direct](examples/sample-log-direct.v) and
[buffered](examples/sample-log-buffered.v) have identical clients. The
buffered provider holds one private cell across a reservation. At nine
cells the direct version delivers four words and the buffered version
delivers one. The client can depend on the following common guarantee.

| Total cells | Sufficient steps | Frames | Possible counts of appended 52s |
|---|---|---|---|
| 5–6 | 33 | 2 | 0, 1, 4 |
| 7–9 | 33 | 2 | 1, 4 |
| 10 or more | 30 | 2 | 4 |

```sh
"$v" demo guarantee log 9
"$v" demo log direct 9 33
"$v" demo log buffered 9 33
```

This table comes from a proof about **any** implementation of the Lean
[append contract](V/SampleLog.lean). It takes a buffer of length `n`, a
width `k` and a word `x`. It requires at least one free cell, caps the
opening draw at `n + k + 9` including dispatch and allows one frame.
A refusal must leave the whole buffer unchanged, debit at most nine steps
and occur below the public success threshold. That threshold is one cell
plus the space for a replacement block under the doubling policy, or
just one cell if the buffer already has room. Success appends exactly
`k` copies of `x`. Providers may succeed earlier.

[SampleLog.submit_verified](V/Retry.lean) checks the retry against
every result the import allows. [Prog.link_sound](V/Contract.lean) then
connects this proof to linked programs. `SampleLog.guarantee` includes
setup, every admission gate and both drops. The always-refusing and
wrong-word implementations both have Lean proofs of nonconformance.
The universal proof concerns the Lean contract and client. The
[`guarantee` command](V/Examples.lean) also elaborates both bundled
source programs and checks their actual draw and exact pair of drops at
the requested size. It reads the sources embedded at build time. Use
`verify FILE` or `trace FILE` to check an edited copy.

## Reference experiments

These Lean models isolate particular contracts and prices. The named
programs above also charge their expressions, saved words and helper
calls. For example, the ingest table below applies to the reference
[structural source](examples/ingest-structural.v). The named ingest
program has its own table above. `demo guarantee ingest` computes the minimum
draw and checks the three dropped arrays in the structural program.

| Program | Result |
|---|---|
| [Codec](V/Codec.lean) | Encoding costs `9*n + 1`, decoding costs `7*n + 1`. Both preserve capacity and undo each other for all 32-bit inputs. |
| [Booking](V/Booking.lean) | Returning a ticket preserves the original words and leaves the promised spare capacity. The four-cell client costs 34 steps and three frames. |
| [Ingest](V/Ingest.lean) | The exact minimum draw at 8, 9, 10 and 11 cells is 48, 55, 55 and 46. A draw of 55 covers all pools of at least seven cells. |
| [Repeated growth](examples/grow.v) | A thousand pushes cost at most 4,002 steps and 3,001 cells. Concrete execution needs 2,036 steps and 1,537 cells. |

```sh
"$v" demo codec encode 8 11,15
"$v" demo booking
"$v" demo guarantee ingest 9
"$v" demo ingest 9 55
"$v" demo ingest-early 9 46
"$v" check examples/grow.v
```

Early release changes which allocation succeeds. The two ingest programs
are separate experiments. The checker makes no automatic lifetime changes.

## What Lean checks

- [Demand](V/Resource.lean) pairs a peak with a signed net debit. For
  successive demands the peak is `max(p₁, n₁ + p₂)` and the net is
  `n₁ + n₂`. Steps, live cells and frames use this same composition.
  A refund can exceed its gate.
- [Prog](V/Core.lean) is a typed command language with products, sums,
  counted loops, calls and a parameter for primitive operations. Its
  reference interpreter computes the selected path and exact charges.
  [Prog.admit_iff](V/Admission.lean) proves that paying each gate agrees
  with the aggregate demand.
- [Static admission](V/Check.lean) [combines two bounds](V/LocalPrice.lean)
  at each sequence and loop. One propagates logical sizes. The other
  [composes potential](V/AmortizedCheck.lean) across owners, calls and
  loops. Each edit uses the size bound at its entry. Releasing the final
  owner resets that bound to zero. Simultaneously live buffers still
  share one size bound. A buffer's potential is `max(0, 2*len - cap)`. Pending slots
  contribute to logical length. Prepaid credits held by a ticket are
  accounted for separately in the [conservation proof](V/Conservation.lean).
- [Verify.sweep_correct](V/Verify.lean) covers every larger pool on
  success. On a definite failure it identifies the smallest violating
  size in the requested range. The [interval proof](V/Stable.lean)
  shows why the checker can advance to the next possible reservation
  change and stop once all reservations succeed.
- [Profile](V/Profile.lean) checks exact uniform funding and compares
  entire drop histories across all larger pools. [Require](V/Require.lean)
  computes the least sufficient storage for a draw, depth and observation.
- [Procedure ceilings](V/Provider.lean) cover all well-typed inputs
  within the declared size. [Stream delivery](V/Delivery.lean) proves
  when the payload must be appended and what survives a refusal. An
  [accepted header](V/Claims.lean) includes the final resource balance.

## Scope

[Named command theorems](V/SourceClaims.lean) connect a successful
parse of a loaded project to the selected header, body and typed program.
[Structural checking](V/Source.lean) starts at the input string.
[Execution receipts](V/Evaluate.lean) identify the exact reference result
and event log. [Certified sweeps](V/Scan.lean) reuse refusal-free prefixes
that stay unchanged at every larger size. The proofs assume the loaded
files, and give the meaning of source by elaboration. There is no separate
source semantics, proof of the filesystem loader or machine cost model.

A [work allowance](docs/Prices.md#checker-limits) limits evaluation and
symbolic comparison. Exhaustion can leave a valid program unproved.
These limits give no wall-clock or host memory guarantee. Use trusted
source trees.

The named language supports exact word formulas, procedure ceilings,
equality of initialized sequences, bounds on owner measures and exits conditional
on input length, spare capacity or reservation width. [Portable admission](V/Portable.lean)
uses the procedure contracts at every call in the compiled client.
[Import.substitute](V/Imports.lean) also supports hand-written Lean
proofs against abstract imports. [Import.substituteWith](V/Refinement.lean)
lets those proofs require additional data laws established in Lean.
Use `relink` to check a named pool's delivery
and concrete budget after changing a provider file. An unannotated pool makes no delivery
promise. `compare` observes array drops, which can miss differences in
intermediate states. Hardware backends, device I/O and task slots stay
in the original project.

## Earlier programs

The root checker, Lean package and executable are **V**. The former
`greenfield/` examples now live in `examples/` with the `.v` extension.
The [first pilot](trials/01-observatory/REPORT.md) keeps its original
filenames and hashes.

The Git tag `pre-greenfield` (revision `704ef7f`) preserves the original
language, documentation, experiments and fifteen trials. Of its 75
`examples/library/*.vlib` files, 17 check unchanged. The
[compatibility probe](tests/loan_compat.py) examines the 44 that define
a mutable array function. All 75 **isolated fixed-length functions**
check with their original annotations. The other 31 functions resize,
stream or commit. Port these with [owning procedures](docs/Pool.md)
and [streams](docs/Stream.md). This measures source compatibility.
For data comparisons see the tests below.

## Reproduce the checks

```sh
lake build
lake test
lake env lean tests/Audit.lean
```

These commands are self-contained. The axiom audit includes private
declarations and the CLI and allows only `propext`, `Classical.choice`
and `Quot.sound`. The suite runs all example programs and independent
Python oracles for heap operations, median maintenance, spanning forests,
thresholds and provider changes. [The law suite](tests/laws.py)
checks relationships between answers from the CLI. Run
`python3 -B tests/laws.py --list` for the catalogue.

Replay both frozen author trials with the current checker. The second
[trial](trials/02-handoff/REPORT.md) uses a generated public interface,
a resumable owner and a storage refusal. The author calculated the
portable estimate exactly before rounding the submitted budget.

```sh
(cd trials/01-observatory && python3 -B score/replay.py ../../.lake/build/bin/v)
(cd trials/02-handoff && python3 -B score/replay.py ../../.lake/build/bin/v)
```

For an optional historical comparison, run `bash tests/compare_legacy.sh`
after building V. It uses the pinned revision in local Git history,
builds a temporary copy and compares codec, booking, log, ingest and
array programs against the old interpreter and Python models. Pass
`--legacy DIR` to reuse a built copy of that revision.
