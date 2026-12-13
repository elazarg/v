# Can a later owner finish a staged batch?

**Partial with both providers.** The [submitted client](attempt/client.vlib) staged every initial batch correctly, including switching queues after a refusal. It could inspect a provisional record but could not remove it. Only three of the 23 complete scenarios passed. Those same three pass with an empty implementation.

## What was held out

The [public interface](public/interface.md) specified a two-owner operation, allocation policy, capacity guarantee, grant, storage and frame bounds. Its two implementations use [opaque tickets](../../examples/library/variable-retry.vlib) and [direct reservation](../../tests/variable_spare.py). The public capacity clause guarantees a minimum on the returned owner. Allocation policy and data preservation are additional behavioral promises from the library author.

After the [freeze](before.json) at `8ff675c`, a fresh Sol 6.2 session received the interface and a request for a constrained owning client with a later consumer. It wrote the [task](public/task.md), [reference](hidden/oracle.py) and [23 fixtures](hidden/cases.json). This is a directed test of ownership. The author picked the depot application, the policy and its limits. The evaluator specified neither suffix removal nor variable ticket emission.

A second fresh Sol 6.2 session received the public materials at about 23:14:55 UTC on 13 December 2026. The [submission](submission.sha256) was sealed by 23:19:27 within a ten-minute allowance. The author used the direct provider through the [wrapper](kit/v). No inspection of either provider or edits outside the submission were reported. The [plan](plan.md) describes the limits of isolation. The evaluator checked the baseline and all four manifests before and after scoring. The original SHA-256 digests are

| Manifest or result | Digest |
| --- | --- |
| [Protocol](protocol.sha256) | `e91c3784dcabe2fe2790097bfd20dbeb22444ef135df17e2d029656b4ff0f48b` |
| [Task](task.sha256) | `0852efe375ab049029b06ab3371c9c07be96cd11ff98e653e378755d49c83940` |
| [Scorer](scorer.sha256) | `00b1f26e5d7d4a176c3ec86ef7906d949c0c7bafc810e598e7e7965f0e0039db` |
| [Submission](submission.sha256) | `178412f1c26c855661538b9c04e91e7fa56a62b765eef9650cb632ce0dcf3ac7` |
| [Results](results.json) | `fd3af90d3ad399385b25440df6e29b880b5776d965be3cb528f4652ada00035c` |

## First result

The [loader](load.py) runs every prefix from the original inputs. A later call consumes the previous call's real outputs. Only after the prefix ends does the harness drop both arrays to observe their words and capacities. The [scorer](score.py) checks the ledger, charges and temporary allocation peak. Both versions received identical V source and fixtures.

| Observation | Direct | Tickets |
| --- | ---: | ---: |
| Admitted cases | 23/23 | 23/23 |
| Initial stages with correct data and capacities | 22/22 | 22/22 |
| All stages including subsequent cycles | 22/24 | 22/24 |
| Finishes with correct contents | 3/25 | 3/25 |
| Correct capacities and occupancy throughout | 16/23 | 16/23 |
| Within the peak cell ceiling | 49/49 | 49/49 |
| No outstanding credits or tasks, clean drop | 49/49 | 49/49 |
| All observations in a scenario | 3/23 | 3/23 |
| Largest stage grant observed / largest spend | 4,110 / 62 | 4,116 / 74 |
| Largest finish grant observed / largest spend | 37 / 37 | 37 / 37 |
| Inferred stage / finish frames | 5 / 3 | 5 / 3 |

One case starts with a finish and no pending marker. Two stages refuse every request. These are the only complete passes. Both later staging discrepancies follow a failed finish in the repeated-cycle case. Unspent obligations in the resource ledger and unfinished application work are distinct. Here the ledger balances even with a pending marker left in the data.

The [first diagnostic](attempt/NOTES.md) concerned `max(2, target)`. Testing whether `target / 2` equals zero solved that in V. Staging makes at most three provider calls. Its two one-word writes use the room promised for the clamped width, so the actual client work is constant outside the provider. The inferred formula still allows additional growth. It cannot infer the whole argument about two successive writes. Finishing omits required work, so its observed charge gives no estimate for a complete algorithm.

## Small counterexample

With four cells, both initially empty arrays consume two headers. Staging parcel zero with both requested widths zero fills the remaining two slots with `[0, 4294967295]`. Finishing one parcel must leave `[0]` at capacity two. The submission leaves both words. No cell is free for a replacement header.

At the frozen revision the pool can pop a word. The [owning language](../../V/PoolSyntax.lean) can fill or cancel a reservation, edit existing positions or call a loan. These operations preserve or increase initialized length on a continuing buffer. A scratch swap can replace an owner but requires a free header and violates the task. This is a structural review of the available operations, not a formal impossibility proof. A second open question is how to emit an arbitrary sequence at cost proportional only to the appended suffix.

The [provider controls](CONTROL.md) separately show why scoring the same client with two providers does not establish a substitution theorem. The trial itself revealed no provider-specific behavioral dependency.

## Replay

From the repository root after `lake build`, run

```sh
python3 -B trials/07-intake/hidden/oracle.py trials/07-intake/hidden/cases.json
python3 -B trials/07-intake/score.py .lake/build/bin/v > /tmp/v-intake.json
diff -u trials/07-intake/results.json /tmp/v-intake.json
```

Replay uses the current binary and verifies the original provider sources, task, submission, loader and scorer. The historical binary and kit documentation are recorded by digest only. The kit used the frozen Funding, Resources and ResourceFlow documents and Ownership with the section “A guarantee that follows a parameter” omitted. The test wrapper used a copy of the original binary and the direct provider from the regression suite.

## Subsequent development

The [development replay](development/README.md) keeps staging intact, adds a complete finish implementation and checks actual work separately from the requested grant. All 49 prefixes passed with each provider after the language changes.
