# V2

[Research goal](Goal.md) · [What each command proves](Verification.md) · [First author pilot](trials/01-observatory/REPORT.md)

V2 checks how much a program needs and what it delivers. A request for
storage can return a charged refusal. The caller keeps the original
array and can release other storage, retry, or return the unfinished
work. A pool can require an exact result across **every larger storage
allowance**, even when the path changes.

V2 is a standalone Lean 4.37 project with no package dependencies. Run
from `greenfield/`. The [price table and expression grammar](Prices.md)
cover helpers, kernels, streams and pools.

```sh
lake build
v2=.lake/build/bin/v2
"$v2" explore examples/ingest.v2 7
"$v2" require examples/ingest.v2 56 2 --drops 99 - 11,23,31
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

## Write and replace a library

[Telemetry](examples/telemetry.v2) imports a procedure that records
nonzero samples. Its header requires all three arrays at drop, including
a report of the first logged sample and the count of missed writes.

```v
pool steps 71 cells 13 frames 2 delivers ([4,0,8,15], [4,8,15], [4,0]) {
```

```sh
"$v2" check examples/telemetry.v2
"$v2" trace examples/telemetry.v2
"$v2" relink examples/telemetry.v2 examples/lib/record.vlib examples/lib/record-compact.vlib
```

The alternative provider saves one frame and preserves delivery. The
[sample-log experiment](Log.md) also includes a provider that always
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
"$v2" check examples/batch/recover.vlib
"$v2" portable examples/batch/recover.v2
"$v2" require examples/batch/recover.v2 26 4 --drops - 42,42
```

The portable budget covers calls to any conforming procedure provider.
The last command checks delivery using the actual implementation.

| Guide | Examples |
|---|---|
| [Named pools, linear types and procedures](Pool.md) | [Preparing storage](examples/prepare.v2), [transferring a ticket](examples/ticket.v2), [resumable delta encoding](examples/segmented-delta.v2) |
| [Resuming and cancelling suspended work](Resumption.md) | [A yield that changes the next price](examples/drain.v2) |
| [Procedure postconditions](Postconditions.md) | [Opaque batches and guarded retries](examples/batch/recover.vlib) |
| [Portable admission](Modules.md#portable-admission) | [Replacing a dependency inside a wrapper](tests/Imports.lean) |
| [Word helpers and exact result promises](Scalar.md) | [Digit scores](examples/words.v2) |
| [Array loans and checked positions](Loan.md) | [Codec](examples/codec.v2), [selection sort](examples/selection-sort.v2), [edit distance](examples/distance.v2) |
| [Streams, cursors and atomic writes](Stream.md) | [Frame escaping](examples/framing.v2), [two-reader merge](examples/merge.v2), [gather](examples/gather.v2) |
| [Modules and provider replacement](Modules.md) | [Sample log](examples/log/client.v2), [compact archive](examples/log/compact.v2) |
| [Larger compositions](examples/graph/README.md) | [Kruskal](examples/graph/kruskal.v2), [online median](examples/median.v2), [priority queue](examples/queue.v2), [journal](examples/journal.v2) |
| [Structural notation for the core](Source.md) | [Saved words](examples/saved.v2), [booking](examples/booking.v2), [repeated growth](examples/grow.v2) |

## Inspect a reservation

The structural frontend makes each move explicit. It shares the typed
storage interpreter and admission rules with named pools.

```sh
log=examples/sample-log-buffered.v2
"$v2" trace "$log" 33 9 2
"$v2" verify "$log" 33 7 2 41,52
"$v2" verify "$log" 30 10 2 41,52,52,52,52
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
"$v2" verify "$log" 31 5 2
"$v2" verify "$log" 33 7 2 41,53
```

The first finds insufficient credit at seven cells, although both five and
ten cells work. The second finds a data mismatch at seven cells. The
[language guide](Source.md) describes how to write a program and how
`check`, `verify`, `run` and `trace` differ.

## A guarantee over every conforming provider

[Direct](examples/sample-log-direct.v2) and
[buffered](examples/sample-log-buffered.v2) have identical clients. The
buffered provider holds one private cell across a reservation. At nine
cells the direct version delivers four words and the buffered version
delivers one. The client can depend on the following common guarantee.

| Total cells | Sufficient steps | Frames | Possible counts of appended 52s |
|---|---|---|---|
| 5–6 | 33 | 2 | 0, 1, 4 |
| 7–9 | 33 | 2 | 1, 4 |
| 10 or more | 30 | 2 | 4 |

```sh
"$v2" guarantee log 9
"$v2" log direct 9 33
"$v2" log buffered 9 33
```

This table comes from a proof about **any** implementation of the Lean
[append contract](V2/SampleLog.lean). It takes a buffer of length `n`, a
width `k` and a word `x`. It requires at least one free cell, caps the
opening draw at `n + k + 9` including dispatch and allows one frame.
A refusal must leave the whole buffer unchanged, debit at most nine steps
and occur below the public success threshold. That threshold is one cell
plus the space for a replacement block under the doubling policy, or
just one cell if the buffer already has room. Success appends exactly
`k` copies of `x`. Providers may succeed earlier.

[SampleLog.submit_verified](V2/Retry.lean) checks the retry against
every result the import allows. [Prog.link_sound](V2/Contract.lean) then
connects this proof to linked programs. `SampleLog.guarantee` includes
setup, every admission gate and both drops. The always-refusing and
wrong-word implementations both have Lean proofs of nonconformance.
The universal proof concerns the Lean contract and client. The
[`guarantee` command](V2/Examples.lean) also elaborates both bundled
source programs and checks their actual draw and exact pair of drops at
the requested size. It reads the sources embedded at build time. Use
`verify FILE` or `trace FILE` to check an edited copy.

## Reference experiments

These Lean models isolate particular contracts and prices. The named
programs above also charge their expressions, saved words and helper
calls. For example, the ingest table below applies to the reference
[structural source](examples/ingest-structural.v2). The named ingest
program has its own table above. `guarantee ingest` computes the minimum
draw and checks the three dropped arrays in the structural program.

| Program | Result |
|---|---|
| [Codec](V2/Codec.lean) | Encoding costs `9*n + 1`, decoding costs `7*n + 1`. Both preserve capacity and undo each other for all 32-bit inputs. |
| [Booking](V2/Booking.lean) | Returning a ticket preserves the original words and leaves the promised spare capacity. The four-cell client costs 34 steps and three frames. |
| [Ingest](V2/Ingest.lean) | The exact minimum draw at 8, 9, 10 and 11 cells is 48, 55, 55 and 46. A draw of 55 covers all pools of at least seven cells. |
| [Repeated growth](examples/grow.v2) | A thousand pushes cost at most 4,002 steps and 3,001 cells. Concrete execution needs 2,036 steps and 1,537 cells. |

```sh
"$v2" codec encode 8 11,15
"$v2" booking
"$v2" guarantee ingest 9
"$v2" ingest 9 55
"$v2" ingest-early 9 46
"$v2" check examples/grow.v2
```

Early release changes which allocation succeeds. The two ingest programs
are separate experiments. The checker makes no automatic lifetime changes.

## What Lean checks

- [Demand](V2/Resource.lean) pairs a peak with a signed net debit. For
  successive demands the peak is `max(p₁, n₁ + p₂)` and the net is
  `n₁ + n₂`. Steps, live cells and frames use this same composition.
  A refund can exceed its gate.
- [Prog](V2/Core.lean) is a typed command language with products, sums,
  counted loops, calls and a parameter for primitive operations. Its
  reference interpreter computes the selected path and exact charges.
  [Prog.admit_iff](V2/Admission.lean) proves that paying each gate agrees
  with the aggregate demand.
- [Static admission](V2/Check.lean) [combines two bounds](V2/LocalPrice.lean)
  at each sequence and loop. One propagates logical sizes. The other
  [composes potential](V2/AmortizedCheck.lean) across owners, calls and
  loops. Each edit uses the size bound at its entry. Releasing the final
  owner resets that bound to zero. Simultaneously live buffers still
  share one size bound. A buffer's potential is `max(0, 2*len - cap)`. Pending slots
  contribute to logical length. Prepaid credits held by a ticket are
  accounted for separately in the [conservation proof](V2/Conservation.lean).
- [Verify.sweep_correct](V2/Verify.lean) covers every larger pool on
  success. On a definite failure it identifies the smallest violating
  size in the requested range. The [interval proof](V2/Stable.lean)
  shows why the checker can advance to the next possible reservation
  change and stop once all reservations succeed.
- [Profile](V2/Profile.lean) checks exact uniform funding and compares
  entire drop histories across all larger pools. [Require](V2/Require.lean)
  computes the least sufficient storage for a draw, depth and observation.
- [Procedure ceilings](V2/Provider.lean) cover all well-typed inputs
  within the declared size. [Stream delivery](V2/Delivery.lean) proves
  when the payload must be appended and what survives a refusal. An
  [accepted header](V2/Claims.lean) includes the final resource balance.

## Scope

[Named command theorems](V2/SourceClaims.lean) connect a successful
parse of a loaded project to the selected header, body and typed program.
[Structural checking](V2/Source.lean) starts at the input string.
[Execution receipts](V2/Evaluate.lean) identify the exact reference result
and event log. [Certified sweeps](V2/Scan.lean) reuse refusal-free prefixes
that stay unchanged at every larger size. The proofs assume the loaded
files, and give the meaning of source by elaboration. There is no separate
source semantics, proof of the filesystem loader or machine cost model.

A [work allowance](Prices.md#checker-limits) limits evaluation and
symbolic comparison. Exhaustion can leave a valid program unproved.
These limits give no wall-clock or host memory guarantee. Use trusted
source trees.

The named language supports exact word formulas, procedure ceilings,
public owner measures and required exits, including progress conditional
on an input owner's capacity or reservation width. [Portable admission](V2/Portable.lean)
uses the procedure contracts at every call in the compiled client.
[Import.substitute](V2/Imports.lean) also supports hand-written Lean
proofs against abstract imports. General predicates on arbitrary data
still require Lean. Use `relink` to check a named pool's delivery
and concrete budget after changing a provider file. An unannotated pool makes no delivery
promise. `compare` observes array drops, which can miss differences in
intermediate states. Hardware backends, device I/O and task slots stay
in the original project.

### Compatibility with the archived language

The [compatibility probe](tests/loan_compat.py) finds 106 mutable array
functions in 44 original libraries. V2 checks 17 whole libraries unchanged.
All 75 isolated fixed-length kernels pass with their original annotations.
64 request inference and 11 declare an explicit ceiling. These results
measure elaboration. They do not establish data equivalence.
The remaining 23 resize and eight stream or commit cases use operations
now expressed through owning procedures and streams. The earlier
`own fn`, `exits` and `prove` syntax requires a port.

From this checkout the following original files work directly.

```sh
"$v2" trace ../examples/library/selection-sort.v
"$v2" check ../examples/exact-words/compact.vlib --against ../examples/exact-words/reference.vlib
```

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

For comparisons with the original checkout, build the original checker
at the repository root and then run the following from `greenfield/`.

```sh
python3 -B tests/differential.py --seed 2026 --cases 128
python3 -B tests/arrays.py --seed 2026 --cases 24
python3 -B tests/loan_compat.py --strict
```

The first compares data and prices for codec, booking, sample log and
both ingest lifetimes. The second compares array outputs against V and
independent Python implementations, including resumable sessions. Use
`--v1` and `--library` to specify an archived binary and examples.
The compatibility probe only requires `--library` for an external tree.
