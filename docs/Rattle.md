# V and Anthropic’s Rattle

*21 December 2026 · V at `9aab9af` · Comparison with the published
[Rattle research preview](https://github.com/anthropics/rattle).*

Suppose a library promises to decode a valid message if the caller provides
enough space. **Enough space for what?** The result must fit the output
buffer. The implementation also needs room to run, including temporary
storage and the call stack. A proof of the first condition can leave the
second open.

Rattle carries functional contracts through an optimizing compiler to a
model of executable bytes. V lets a caller calculate a sufficient budget
and check what that budget buys in an abstract machine. The missing link
is a proof that a budget stated at a library boundary remains sufficient
after compilation. Anthropic identifies this as an
[open research problem](https://github.com/anthropics/rattle/blob/main/README.md).

## What each system checks

| Question | Rattle | V |
| --- | --- | --- |
| How does the author state a law? | Rust-like functions carry `requires` and `ensures` written in AnTT. Borrow checking, tactics and handwritten proofs discharge obligations. | V checks a limited vocabulary of public facts and prices. Authors can attach stronger laws to the same exports in Lean. |
| What does termination mean? | A `#[total]` function must terminate under the scheduling assumptions and cannot panic. Resource exhaustion remains possible. | The reference interpreter computes a result and a receipt. Admission checks that each modeled gate can be funded. A charged refusal can be that result. |
| What can a caller budget? | Programs can specify buffer requirements. The backend theorem bounds certain requests in aggregate, permits stack overflow at calls and gives no time bound. | A public bill bounds abstract steps, cells and frames. The caller can also check delivery across a range of storage allowances. |
| Where does the proof end? | The frontend’s translation to MIR is trusted. For covered builds without foreign code, backend refinement relates a modeled x86-64 Linux process to MIR under stated assumptions. | Lean checks claims about the typed program returned by elaboration. V has no proved conversion from its charges to CPU time, physical memory or machine stack space. |

See Rattle’s [language guide](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md),
[backend theorem](https://github.com/anthropics/rattle/blob/main/rattle/compiler/backend/refinement/README.md)
and [trust assumptions](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).
V’s [verification boundary](Verification.md) identifies the theorem and
premises behind each command.

## Two ways to ask whether a program will deliver

### Rattle’s decoder

Three [zlib implementations](https://github.com/anthropics/rattle/blob/main/rattle/examples/zlib/README.md)
share a specification, including one using handwritten AVX-512 assembly.
For a valid stream, a `TooSmall` result implies that the decoded bytes
would exceed the supplied output buffer. A decoder that always returns
`TooSmall` would violate the contract. Malformed streams have a different
rule.

This is a meaningful progress guarantee about the algorithm. An executable
that exhausts its stack immediately can still satisfy the backend theorem.
The caller needs a separate reason to believe the process will reach the
point where it can return a result.

### V’s ingest client

The [client](../examples/ingest.v) tries to append sample 31. If storage
is refused, it keeps packet 42 pending, drops a decoding buffer and retries.
Run these commands from the repository root after `lake build`.

```sh
v=.lake/build/bin/v
"$v" explore examples/ingest.v 7
"$v" require examples/ingest.v 56 2 --drops 99 - 11,23,31
```

| Cells | Minimum step draw at two frames | Outcome |
| --- | ---: | --- |
| 7–8 | 49 | Both attempts refuse. Packet 42 remains pending. |
| 9–10 | 56 | The retry delivers sample 31 and retires packet 42. |
| 11 and above | 46 | The first attempt delivers the sample. |

A 50-step draw admits the first and last intervals but misses the middle
one. Testing just the smallest and largest pools would miss that failure.
With 56 steps and two frames, `require` establishes that **nine cells is the
minimum storage threshold that guarantees delivery from there on**.

The claim covers this linked program. A [portable price](Portable.md)
can guarantee admission across replacements while the result changes.
A caller relying on particular words needs a delivery check after relinking
or evidence that the replacement satisfies a sufficiently strong law.

## How proofs compose

Rattle’s zlib example shows how far implementations can diverge while
meeting one behavioral specification. V’s [paired reader](Resumption.md#pair-two-readers)
shows why the choice of specification matters. Replacing an unmatched
word with zero preserves every published length. It breaks the promise
that both remaining sequences are returned intact.

The [Duet proof](../Proofs/Duet.lean) uses the selected readers’ sequence
laws. A [third library](../Proofs/Primed.lean) uses Duet’s start and step
laws to prove that it gets back the exact two words it pushed. V checks
the yield and remaining lengths. Lean checks the word-level argument.
The [proof guide](Lean.md#compose-procedure-laws) explains when a linked
body proof can supply a law for the next caller.

There is also a human question. Can an unfamiliar author predict the
budget before running the checker? In the [label press pilot](../trials/02-handoff/REPORT.md),
the author’s hand calculation matched the portable estimate of 108 steps,
33 cells and two frames. That is one successful prediction. It establishes
neither a general usability result nor a comparison with Rattle users.

## A proposed experiment

Start with the ingest client on a small target with explicit stack frames
and a fixed storage arena. Keep the public bill stable across two
implementations. For each implementation, prove a translation from the
bill to sufficient target resources, including temporary storage, dispatch
and cleanup. State the target assumptions and measure work in target
instructions before making any claim about elapsed time.

The test is whether the translated budget rules out resource aborts and
preserves the promised observations for every covered allowance. Keep the
middle interval as a regression case. An optimization that releases the
decoding buffer earlier can change which request succeeds. Its proof must
identify whether the contract requires the same sequence of refusals or
only the same final delivery.

This experiment would test the part of the design that neither project
currently establishes end to end. It does not require adopting a new proof
assistant or committing V to a particular backend.
