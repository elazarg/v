# Finishing a batch without copying the prefix

The [development library](client.vlib) passed all 23 original cases and 49 call prefixes with each provider. The [frozen attempt](../REPORT.md) remains at 3/23. This replay uses a known task.

The stage routines are unchanged. Finish reads each candidate's last word with an immediately returning reverse scan. The first pending marker selects the source. The library removes the marker, reads the parcel number and removes that word too. Each removal retains capacity. The parcel number stays in a local word across the call that needs both owners.

```v
first { trim 1; }
match first {
  ok {
    borrow first.intakeReadTail() into parcel;
    first { trim 1; }
    match first {
      ok { call intakePublish(parcel, actual); }
      short {}
    }
  }
  short {}
}
```

A zero count finishes here. Otherwise the provider first tries the original owner. On refusal it tries three slots on the peer. If that also fails, both records have already been cleaned. No third array or saved word cell is needed. On a successful reservation the stated minimum covers the writes, either one run of the actual length or three single-word writes. This follows from the public contract and the code. The symbolic growth bound still allows those writes to resize.

## Cost of publication

The successful ticket path fills a run and numbers it backwards. The remaining count starts at the run length and decreases once per visit. The visit with remaining count one writes the first ticket and exits immediately. Each earlier visit writes the corresponding offset, modulo 2³¹. The task's largest allowed offset plus the largest parcel number fits an unsigned 32-bit word. The helper never reaches the old queue prefix. Stage has bounded control flow and constant client work. Finish has constant client work plus work linear in the number of words published. These are arguments about the library under the task preconditions. Lean checks the general resource bounds of the program.

The [replay](replay.py) varies the existing primary length while keeping the publication in place. The two queue lengths leave spare capacity for all five tickets. The table shows the finish receipt alone.

| Finish on primary | Direct grant | Direct spent | Ticket grant | Ticket spent |
| --- | ---: | ---: | ---: | ---: |
| No pending record, either length | 21 | 21 | 21 | 21 |
| Zero actual, either length | 31 | 31 | 31 | 31 |
| Five tickets after 17 words | 388 | 129 | 394 | 135 |
| Five tickets after 1,025 words | 15,508 | 129 | 15,514 | 135 |

The checker can bound a loop that unconditionally returns on its first visit by a constant. For a conditional return it still reserves for visiting the entire array. A caller with just enough credits for the observed work can therefore fail admission. This limitation remains even though all measured workloads satisfy the task's work requirement. The [results](results.json) include every receipt, observed capacity, peak and inferred entry bound.

Run `python3 -B trials/07-intake/development/replay.py .lake/build/bin/v` from the repository root. The provider installation, loader, oracle and scoring functions are shared with the frozen run. Add `--stress` for 72 seeded two-cycle scenarios per provider, varying initial contents, pool slack, clamped widths and serial wraparound. All passed with both providers.

## Checking the provider boundary

The [modular replay](modular.py) changes all five calls to the replaceable provider to `call contract prepareCapture(...)`. It leaves the client's internal helpers linked. It then adds one verified line to both providers in temporary files and runs the same client again.

```v
on Full grant <= capacity + width + 10, extra_cells <= 0;
```

The two modular runs produced identical inferred client bounds across providers. For each provider all 49 prefix observations, including grants actually requested, charges, refunds, contents, cleanup and storage, matched that provider's original linked run. [Full formulas and counts](modular.json) are recorded for replay.

The table evaluates the inferred finish formulas with `capacity = 8` and `actual = 5`. These are static bounds. The scaling table above gives concrete measurements.

| Evidence available to the checker | Grant bound | Extra cells | Frames |
| --- | ---: | ---: | ---: |
| Linked direct reservation | 436 | 231 | 5 |
| Linked tickets | 445 | 231 | 5 |
| Either public contract | 767 | 1,078 | 5 |
| Either contract with the Full clause | 524 | 322 | 5 |

The first public version must allow the original reservation to have retained its whole allocation budget on failure. A subsequent request is then priced against that larger capacity. The Full clause removes this uncertainty for the next request. Staging's worst-case bound remained the same after the refinement. The modular formulas still conservatively allow the entire peak to become retained growth on success. The full linked implementation knows more about both growth and debit.

Run `python3 -B trials/07-intake/development/modular.py .lake/build/bin/v` from the repository root. Both comparisons are development results. The original frozen result is unchanged.

## Credit and storage after return

The [second replay](residuals.py) varies two additional promises independently on top of the Full refinement. Both providers verified the following clauses together.

```v
on Full grant <= capacity + width + 10, extra_cells <= 0, net_debit <= 10;
on Ready growth <= capacity + width;
```

The table evaluates [the inferred formulas](residuals.json) at capacity 8, target 5, minimum 3 and actual 5. Every row uses five frames. All four versions produced identical client formulas across providers. Each reproduced all 49 of its own provider's linked prefix receipts.

| Added promise | Stage grant | Stage extra cells | Finish grant | Finish extra cells |
| --- | ---: | ---: | ---: | ---: |
| Neither | 1,070 | 1,681 | 524 | 322 |
| Full debit | 1,070 | 1,681 | 524 | 322 |
| Ready growth | 471 | 589 | 404 | 226 |
| Both | 471 | 589 | 404 | 226 |

Reducing the allowed growth shrinks the capacity used to price later operations. Debit changes one term of the finish grant. With the growth cap in place that term falls from `16*capacity + actual + 112` to `15*capacity + 112`. The other term, `31*capacity + 17*actual + 71`, controls the maximum at the sample input. The [smaller retry example](../../../tests/residuals.py) isolates a case where the refusal debit decides whether the caller verifies.

Finish has a tighter estimate here than either linked implementation. The checker [merges wide flows](../../../V/LinearFlow.lean) above 16 paths or terms. Inspecting the flows showed six paths in `intakeFinishStaged` under the public contract, compared with eleven for linked direct calls and ten for linked tickets. The two uses of that helper and the empty branch fit in 13 paths under the public contract. Each linked `finishBatch` ended up with just two paths and a single grant term. Staging still benefits from linked analysis. At these inputs the linked direct and ticket grants for staging are 159 and 171 respectively.

Reproduce with `python3 -B trials/07-intake/development/residuals.py .lake/build/bin/v`. These comparisons use temporary copies of the development client and providers. The frozen task and submission are unchanged.

## Limiting the numbering scan

The [visit-limit replay](limited.py) changes only the numbering loop in temporary copies. It replaces two conditional returns with a limit read at loop entry. The body still decrements the remaining count to compute ticket numbers.

```v
fn intakeNumberTickets(mut array queue, word parcel, word count) steps infer {
  let remaining = count;
  for ticket in reverse queue limit count {
    set ticket = (parcel + remaining - 1) % 2147483648;
    set remaining = remaining - 1;
  }
}
```

The helper has two verified ceilings, `13*n + 4` and `13*count + 4`. The runtime gate uses the smaller. Across 23 cases, all 49 prefixes per provider still pass the same oracle and agree with the original development run on ownership, storage, cleanup and peak cells. The credit receipts change because the loop no longer checks a separate exit condition on every visit. The [results](limited.json) include the one-ticket, empty and cleanup cases too.

| Five tickets in place | Original grant | Original work | Limited grant | Limited work |
| --- | ---: | ---: | ---: | ---: |
| Direct after 17 words | 388 | 129 | 123 | 123 |
| Direct after 1,025 words | 15,508 | 129 | 123 | 123 |
| Tickets after 17 words | 394 | 135 | 129 | 129 |
| Tickets after 1,025 words | 15,514 | 135 | 129 | 129 |

These rows measure `finishBatch` alone. Both queues have space for all five new words. The funding probe supplies two later credits for the final drops to isolate the finish gate. At 1,025 words, the direct pool still needs an opening draw of 3,241 for setup, staging and finishing. With one fewer it reaches the finish gate with 122 available and is rejected. The original client is rejected even with 3,241.

**The static contract still covers other paths.** Growth, copying and deferral can depend on capacity. At capacity eight and actual five the linked finish grants are 298 for direct and 307 for tickets. Combining the limited scan with [both public promises](#credit-and-storage-after-return) gives both providers the same two-term grant, `max(capacity + 15*actual + 71, 15*capacity + 112)`, which evaluates to 232. This final comparison checks the formulas. The prefix and funding probes above use linked calls.

Reproduce with `python3 -B trials/07-intake/development/limited.py .lake/build/bin/v`. This is a development replay of a known task.
