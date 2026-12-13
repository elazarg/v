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
