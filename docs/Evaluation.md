# Evaluating V on an unseen library

> The trials under `trials/` used the original language. Keep results for
> the [V2 research goal](../greenfield/Goal.md) separate when reusing this protocol.

## Who writes and who checks?

AI authors write the libraries and clients. A human reviewer should be able to reconstruct a small case from the source and public rules, run it, and identify which conclusion depends on a proof, an observation or an assumption. The experiment measures what the AI author can accomplish with the supplied interface. It makes no claim about how easily people learn V.

For a new trial, separate the task designer, implementer and scorer. Record which model or session performed each role, what it saw, what it predicted before execution, and any assistance or retries. Preserve the original brief, first submission, diagnostic and scorer alongside later corrections. A development example can target a known weakness. Label it separately from a held-out trial.

Give each result a short audit path.

1. Show a minimal input, the public promise and the expected exit. Count the live owners, sufficient budget and work by hand. State whether dispatch and cleanup are included.
2. Publish the command and expected result at a boundary. Compare an adjacent failure or refusal. Check both the resource ledger and returned data against an independent calculation.
3. Challenge the claim with a plausible faulty implementation. Record which check caught it and which checks still passed. Link the exact [Lean statement](Verification.md) when making a formal claim.

The [timer exercise](Language.md#count-the-evaluations) is a development example. A separate AI author received the three evaluation sites, the two-step saving and the pass rules. It used the old checker at `5bee12f` and predicted 52, 70 and 87 steps for the new semantics before seeing the new executable. The [scorer](../tests/guarded_work.py) checks the prediction, the padded control and each call receipt. The [sample log walkthrough](../examples/sample-log/README.md) revisits a known client with independent resource and data controls. Neither exercise adds to the trial count.

The [shipping exercise](Interactions.md#count-a-call-that-runs-and-one-that-is-skipped) is also development work. A separate AI author received the new calling rule and was asked to retain an address across a call and skip the call on a second input. It predicted the outputs, 47 steps spent, 64 opening credits, four peak cells and two frames before running V. A [test of the body receipts](../TestSuite/ArrayCalls.lean) distinguishes the two frames required at entry from the one actually used on the miss. The [extraction comparison](../tests/sample_extract.py) uses two established libraries, so these tests stay outside the unseen trials.

For the [meter exercise](Interactions.md#extract-a-helper-from-an-amortized-loop), an AI author predicted all three versions from the calling and stride rules before running them. The [test](../tests/stride_edit.py) reproduces both the larger grant after extraction and the unchanged work when switching to ordinary visits. The [proof](Verification.md#check-the-whole-meter-loop) then checks the extracted and original versions on all inputs. A separate author [tested packed readings](../tests/amortized_calls.py) with calls on both advancing and idle paths. These are development examples.

## Archived trials

[CI replay](../tests/replay.sh) compares archived results against the **current checker**. This tests compatibility. Reproducing a historical run requires its original executable or a verified rebuild, the scorer and the original inputs. A digest alone cannot recover a missing executable. The number of scored cases measures coverage within a submission. It gives no estimate of variation among independent authors.

**[Queue service](../trials/15-queue-service/REPORT.md)** was chosen, implemented and scored by three fresh AI sessions using the same model. The author saw public documentation and the task, with no checker feedback. The first submission matched 81 calls in 48 clients. It predicted the exact funding for two ticks, both with and without binding the results. Ignoring the per-queue limit kept the same checked summary and failed 27 clients. The task supplied the two public outputs. Only the other cases were hidden from the author.

**[Enrollment](../trials/14-enrollment/REPORT.md)** is a project-selected exercise on two independently implemented providers. A new author used public contracts to enroll an identifier in two rosters. The first response passed 133/133 schedules per provider and predicted the effect of cancellation on spare capacity. The two providers spent different amounts of work in every schedule. The scorer required a visibility correction before execution.

**The [cross-model trial](../trials/13-cross-model/REPORT.md)** tested an in-place descriptor library. Sonnet chose the task and Opus submitted a solution in one response. It passed all 290 two-call schedules. The suite detected all 11 seeded faults. A resource-compatible control passed only 26 schedules. A later [16-bit truncation](../trials/13-cross-model/development/README.md#boundary-length-and-export-regressions) passed the original 290 schedules but failed 17 of 50 added cases.

**The first ten unseen trials and two follow-up exercises.** Separate Sol sessions proposed tasks without project history. The main session implemented the first two. Fresh Sol sessions wrote the remaining submissions using public documentation. The main session evaluated all ten. These are tests of the language on unseen tasks. Human usability remains unmeasured.

| Trial | Frozen result | Development result |
| --- | --- | --- |
| [Sorted arrays](../trials/01-bisect/README.md) | 310/354 cases. One client could not call an insertion helper in a loop. | 354/354 on the same source after adding batch calls. |
| [Bounded selection and merge](../trials/02-heapq/README.md) | 205/205 matching outputs. All five entries exceeded their required time complexity. | [Heap selection and merge](../trials/02-heapq/README.md#development-replay-with-heaps) match 205/205 and meet all five time and storage requirements in the abstract model. |
| [Parcel audit](../trials/03-parcel-audit/REPORT.md) | 13/14 cases with each provider. Pool calls could not accept a computed count. | [New V client](../trials/03-parcel-audit/DEVELOPMENT.md) passes 14/14 plus four regression cases per provider. The frozen attempt needed Python to pass all 14. |
| [Latency review](../trials/04-latency/REPORT.md) | 18/18 cases per provider, identical public preflight and correct acquisition order including ties. | The unchanged client passed another 109 cases per provider. The budget probe distinguishes required funding from reported work. |
| [Sensor clipping](../trials/05-clipping/REPORT.md) | 22/22 per provider including both selectors, clipped data and the earliest longest run of changes. | 260/260 more per provider. One fewer step, cell or frame failed on the boundary case. |
| [Resumable telemetry](../trials/06-telemetry/REPORT.md) | **Both partial.** Both returned 20/20 correct arrays with cleanup. One reread consumed data. The other scanned at close and exceeded its grant in 15 cases. | A [prefix probe](../trials/06-telemetry/contrast.json) distinguishes sessions which agree if closed immediately. [Scalar loans](Ownership.md#keeping-a-returned-word) now resolve the first diagnostic. A [changed layout](../trials/06-telemetry/development/README.md) matched all 238 prefix runs but needed too much space in three fixtures. A [private-state replay](../trials/06-telemetry/private/README.md) passed all 238 prefixes with the original layout and limits. It checked indexed access sequences independently of returned values. |
| [Offline parcel intake](../trials/07-intake/REPORT.md) | 3/23 complete cases with each provider. All 22 initial stages passed. The client could not remove a provisional record without replacing the array. | [Development](../trials/07-intake/development/README.md) passes all 49 prefixes per provider. [Provider controls](../trials/07-intake/CONTROL.md) isolate dependence on inferred prices and hidden branches. |
| [Audited reports](../trials/08-reports/REPORT.md) | 18/18 with each provider, including retries under shared space pressure. The optional smoke program misplaced an import. | [Typed client proof and 378 comparisons](Modularity.md#evidence-from-audited-reports) against the compiled submission. |
| [Stock transfers](../trials/09-stock/REPORT.md) | Two submissions each scored 100/100. Both passed all 25 schedules with zero free cells and all 92 prefix checks. | A client using three contract calls verified the same bound with both libraries and a faulty control. Only the behavioral test detected the missing debit. |
| [Print queue](../trials/10-print/REPORT.md) | 0/26 schedules admitted with either provider. Two dynamic suffix removals made the declared grant unprovable. | A second price proof admits the unchanged client for 26/26 schedules and 99/99 prefixes per provider. Direct prefix removal eliminates a word-sized indexing assumption. A faulty provider passes the contract check and fails 22 schedules. |

A separate [weighted histogram exercise](../trials/11-histogram/REPORT.md) tested the new shared-reader forms. The implementing team chose the task and supplied a syntax brief. The first submission passed and a seeded replay checked 156 cases. A second author wrote [two change detectors and a shared client](../trials/12-changes/REPORT.md) from the public documentation and CLI without a syntax brief. Both passed the first check and all 150 reference cases. A faulty implementation passed the same resource check and failed 80 data comparisons. A later [parity mutation](../trials/12-changes/REPORT.md#follow-up-mutation-test) passed every original case and failed 27 of 66 new cases with varied words. The implementing team also chose this task. Keep both exercises separate from the ten unseen trials.

All [example libraries](../examples/library), all twelve unseen trials and three follow-up exercises now count as development material. Future trials must use fresh material. The prediction below records the state before the first trial.

### Small queue controls

This is a development study of an exposed task. It contributes no new independent author samples. Reproduce it with `python3 -B tests/queue_contrast.py .lake/build/bin/v`.

The [test](../tests/queue_contrast.py) enumerates every array of zero to three queues with counts from zero to two. The budget and limit each range from zero to three, giving 640 inputs. For each prefix, its total service must be the smaller of the original budget and the sum of the individually capped demands. Subtracting adjacent prefix totals gives each queue’s service. This calculation avoids updating the budget in a loop like the submission.

The [submission](../trials/15-queue-service/attempt-1.vlib) agrees on every input. Each faulty version passes the resource comparison and spends the same number of steps as the submission for every case. For each batch of 32 fresh arrays, [pool comparison](Modularity.md#compare-two-closed-executions) reports the first differing event or confirms agreement throughout. The data columns can overlap.

| Fault | Wrong cases | Wrong arrays | Wrong returned budgets |
| --- | ---: | ---: | ---: |
| [Ignore the limit](../trials/15-queue-service/ignore-limit.vlib) | 150 | 150 | 132 |
| Serve in reverse order | 142 | 142 | 0 |
| Keep the original budget at each visit | 324 | 142 | 324 |
| Replace the queue’s demand with the limit | 206 | 206 | 102 |
| Leave queue lengths unchanged | 324 | 324 | 0 |
| Return the final service amount | 288 | 0 | 288 |

The last two controls isolate the two observations. An oracle restricted to either the buffer or the returned word misses one of them. Five faults were added during development after the submission was visible. The first is the archived control. These counts describe the stated finite domain and say nothing about the frequency of mistakes by new authors.

## Question and prediction

Can a programmer implement a previously unseen library against a frozen V toolchain, preserving its behavior, sharing its implementation across clients and checking its resource contracts?

The prediction before trial 01 was that libraries based on sequential buffer passes, local word state and bounded output per input can be implemented directly. Record failures even when there is a workaround.

| Library requirement | Development evidence | Limits to test |
| --- | --- | --- |
| Share helpers across clients | The codec works unchanged in two clients. | Imports share one namespace. |
| Return a word with possible allocation failure | Journal clients distinguish a valid zero from refusal and retry. | Results carry at most one word. |
| Continue after growth | [Verification](../examples/library/continued.vlib) scans the new length after a successful child. | The child can append once. The continuation must preserve length and capacity. |
| Read several arrays | [Concatenation](../examples/library/concatenate.vlib) appends two inputs and computes a checksum. | One destination, sequential source scans, no indexed join or lockstep merge. |
| Produce variable-length output | [Framing](../examples/library/framing.vlib) escapes words and appends a terminator under one capacity check. | Streams start at the pool. Emissions per visit have a static ceiling. |
| Keep private state | Private linear objects carry owners and obligations across calls. | No direct private word field for a reading returned by a loan. |
| Meet a target budget | Both array and register functions have direct and inline prices. | Array equivalence has differential tests. Register lowering has a general proof. |

Selecting an unseen task by these rows would bias the experiment.

The [logarithmic search rewrite](../trials/01-bisect/README.md#separate-lengths-and-logarithmic-search) and the separate-length reservation rule both pass all first-trial cases. These changes address the first trial’s measured shortcomings.

The first trial exposed a gap in task selection. A positional search implemented by a linear scan met a specification that required only a finite upper bound. Trial 02 [specified time and storage ceilings](../trials/02-heapq/task/spec.md) before implementation. Its [report](../trials/02-heapq/REPORT.md) derives the violation from loop counts and checks the trend with scaling probes. The compiler accepted valid upper bounds for the submitted code. Comparing those bounds and the actual algorithm to the requested complexity was a separate evaluation step.

The development replays isolate successive changes. [Independent cursors](../trials/02-heapq/development.json) remove the repeated insertion loop in merge. [Scalar guards](../trials/02-heapq/guards.json) eliminate the scan and reservation when a selector receives a zero count. [Bounded growth](../trials/02-heapq/bounded.json) caps the slot allowance before a scan. In the [space probe](../tests/selection_baseline.py) both selectors now admit all 34 exact-space calls. A 128-word input with a one-word result needs one slot. Its direct call uses three frames, up from two. That version still scans each shortlist.

The [spare-slot replay](../trials/02-heapq/README.md#development-replay-with-spare-slot-pricing) separates a better grant from a faster algorithm. Requesting all 128 words now reserves 140,228 steps including dispatch, down from 148,356. Both versions spend 140,228. [Sorted arrays](../trials/01-bisect/search-spare.json) and [bounded selection](../trials/02-heapq/bounded-spare.json) still match all reference cases.

[Heap selection](../trials/02-heapq/heap.json) changes the algorithm while retaining the same task and oracle. All 205 answers still match. On 128 ascending words, taking all of them now costs 37,480 charged steps. Taking one now costs 4,473, up from 3,957. The [derivation](../trials/02-heapq/README.md#deriving-the-bounds) explains the asymptotic guarantees independently of these probes. Comparing the [initial heap grant](../trials/02-heapq/heap-before-pricing.json) with the revised one separately measures a proof improvement.

## Client trial protocol

Freeze the toolchain, [shortlist interface](../examples/library/shortlist.vlib), both providers, their dependencies, README and resource documentation before selecting the next client. Give a fresh task author the public behavior and resource terms. Use a separate implementer with no project history. The implementer may use the public notes, V language documentation and frozen CLI. Record any implementation inspection, edits outside the client, or provider-specific assumptions. Keep the task and client outside the repository through the first scoring pass.

Both public calls require an empty destination for their selection semantics. They return the smallest words in ascending order or the largest in descending order, retaining duplicates. The result length is the smaller of the input length and the requested count. Treat those as functional promises supplied by the author. Only the resource receipt and growth interval are certified. Run identical clients against both providers, switching only the import in a temporary copy of the interface. Compare results, preflight requirements, actual charges and rejected boundary cases separately. A client that needs an unstated implementation fact counts as an abstraction failure even if both executions pass.

## Replication design

For the next comparison across models, publish the protocol and the hashes of the sealed task, scorer, hidden cases and checker before releasing the task. Retain an externally timestamped revision. Record the model versions, sampling settings and exact prompt. Give each of two model families at least three independent sessions per task with identical public material, tools disabled and no retries. Keep checker-assisted attempts in a separate group.

Score every first response, including syntax failures. Report submissions passing all requirements over submissions attempted per task and family. Also report prediction accuracy separately from data correctness. Have an independent reviewer introduce a plausible fault in each working submission without seeing the hidden cases. Record whether admission, the behavior tests, both or neither detect it. Keep later test additions separate from the initial score.

## Before opening the task

1. Have an independent person or isolated agent select the task from outside the development examples. Before revealing it, they should record its version, public operations, inputs, edge cases, reference outputs and whether asymptotic bounds are required. When relevant, include pairs with equal total size but different input lengths. Keep reference cases separate from examples used to develop the translation. Select by the intended use of V, without filtering for the features currently supported.
2. Run the commands below from the repository root. The baseline tool uses Python 3.11 or later. Save the baseline outside the source tree. Keep the binary and source snapshot if the evaluation will run on another machine. The digest identifies exact files and cannot reconstruct them. The [freeze tool](../tests/freeze_trial.py) discovers source, documentation, tests, examples, experimental controls and archived trials in their maintained directories. It skips hidden entries and Python bytecode caches. Keep temporary evaluation files outside those directories.
3. Record the task version or digest, baseline digest, evaluator, time allowance and allowed dependencies. Fix the required behavior and limits before seeing results. Keep trial files outside the development corpus until the first result has been recorded.

```sh
lake build
lake test
baseline=$(mktemp -d)
python3 tests/freeze_trial.py record "$baseline/before.json"
cp .lake/build/bin/v "$baseline/v"
python3 tests/freeze_trial.py verify-cli "$baseline/before.json" "$baseline/v"
python3 tests/freeze_trial.py verify "$baseline/before.json"
```

Retain this directory in the trial archive outside the checkout. After development resumes, use `verify-cli` with the trusted manifest and saved executable to check the binary alone. The full `verify` command also checks the current source tree and build. Archive the source revision and runtime dependencies separately.

To repeat a **whole archive replay at the recorded revision**, restore its source tree and run `bash tests/replay.sh --baseline "$baseline"`. The script copies the retained checker to a temporary directory and verifies that copy and every recorded input before invoking any scorer. It checks again after the last score to detect files that changed during replay. It needs no current build. A changed source, scorer, fixture or checker stops the run. Only run archived binaries from a trusted source. The hashes verify byte identity. Provenance requires independent evidence.

With no option, `bash tests/replay.sh` tests compatibility with the current build. CI records a snapshot of the revision under test and runs the verified mode against it. Neither mode recreates a trial’s historical first run in the absence of its original checker and inputs.

For a test of library abstraction, freeze the library source and public interface alongside the language before choosing a fresh client. Measure which facts the client had to learn from the implementation, which bounds it could establish from the interface and any changes required outside the library. The [reservation study](Ownership.md) supplies a development example. It is outside the blind trials.

## First attempt

Allow V source, library declarations, client programs and test fixtures. Use the frozen binary. Keep the reference calculation outside the V implementation. A wrapper that computes an answer in the host or specializes a function to known inputs does not implement that operation.

For each required operation, record whether it can be expressed, whether the checker admits it and whether its outputs match the independent reference. Keep the first diagnostic and smallest failing input. Exercise the unchanged library through two clients when the interface admits two uses. Check the boundary cases defined by the task, including deliberately insufficient budgets where the required limit is known. Record the advertised and observed steps, frames and cells separately. A conservative bound need not be attained by the observed cases.

```sh
"$baseline/v" check /path/to/library.vlib
"$baseline/v" check /path/to/client.v
"$baseline/v" trace /path/to/client.v
python3 tests/freeze_trial.py verify "$baseline/before.json"
```

| Record for each operation | Evidence |
| --- | --- |
| Coverage | Required, implemented, admitted, correct on all reference cases |
| Reuse | Which clients shared the source and whether any code was duplicated |
| Cost | Exported formulas, observed charges and peaks, rejected limits |
| Friction | First failure, host workarounds, annotations, manual proofs and time spent |

Report a full pass only if all required operations and cases succeed with the frozen implementation, resource limits hold, and the reuse requirement is met. Report partial results with denominators. Classify blockers separately as missing expressiveness, failure to establish a valid bound, incorrect behavior, excessive resource demand or tooling friction. A changed baseline invalidates a frozen run. A single pass supports a claim about that task alone.

After the first report, move counterexamples into the regression suite and improve V. Label subsequent reruns on that library as development results. Use fresh unseen material to evaluate generalization again.

## Development rehearsal

Two clients use one [codec](../examples/library/codec.vlib). The [counter](../examples/library/counter.v) uses a nonzero checkpoint and takes 104 steps, 13 peak cells and one frame. The [accelerometer](../examples/library/accelerometer.v) uses second differences and takes 194 steps, 13 peak cells and two frames. The tests check all 216 triples over six boundary words, the empty buffer, two singletons and one longer sequence. Each of these 220 inputs is checked against six starting values for first differences and one zero-based second-difference calculation.

This exposed two requirements during development. Word arithmetic must wrap at every operator so that a negative delta can be represented. A caller that continues after a helper needs evidence that the initialized length and capacity survive the call. The [call implementation](../V/Borrow.lean) carries that evidence. The [workload suite](../Workloads.lean) compares intermediate encodings with a separate calculation and checks the final words, exact costs and stack depths.


The first rehearsal suggested that passing a scalar between calls would be a limitation. The second used encoder calibration to test that prediction during development. It led to typed word results and a tighter bound for loops that always return. On the five-word capture the inferred reservation fell from 61 to 43 steps, with 34 steps spent in both versions. For the empty capture it rose from 11 to 13, with 11 spent. These observations concern the development examples only.

The third rehearsal combined a word result with fallible growth. In the journal, an earlier restriction forced every client to pass the initial sum. A forwarding wrapper now supplies that default. Its refusal costs six steps instead of the underlying two. A client still owns the policy of which storage to release and when to retry. See the [workload measurements](workloads.md#append-to-a-journal-and-return-a-checksum).

The next rehearsal exercised [continuation, concatenation and framing](workloads.md#continuation-concatenation-and-framing). Two issues surfaced. Charging every loop for all input words inflated the concatenation bound to `43*n + 15`. Grouping rates by formal reduced it to `21*n + 15`. Placing the end marker in the client could leave an incomplete frame if the last resize failed. A stream can now include the marker in its checked operation.

## Writing a client from the public contract

This was a development exercise on a known task. A fresh Sol session received the signature, resource clauses and behavior of `appendSamples`, plus the project documentation. It could run its own client against two fixed providers but could not inspect either provider, existing client files, compiler sources or tests. The author used the [ingestion walkthrough](../examples/README.md) for the product match and trim, the [reference](Language.md) for pools and exits, and the [guide](Guide.md) and [modularity notes](Modularity.md) to interpret results. No implementation detail or follow-up help was requested.

The first submission checked against both providers unchanged. The [saved client](../examples/library/sample-log-pair.v) differs only in the import filename so it can sit beside both libraries. It starts with a log containing 41 and a scratch array containing 9. It requests four copies of 52 and trims the scratch item only if the first request succeeds. On refusal it retries with one copy. Both arrays must survive every path and be dropped at the end.

| Cells | Direct provider | Buffered provider | Work, direct / buffered |
| ---: | --- | --- | ---: |
| 4 | Both refused | Cannot start | 23 / — |
| 5 | Both refused | Both refused | 23 / 31 |
| 6 | Retry succeeds | Both refused | 25 / 31 |
| 7–8 | Retry succeeds | Retry succeeds | 25 / 33 |
| 9 | First succeeds | Retry succeeds | 26 / 33 |
| 10–12 | First succeeds | First succeeds | 26 / 30 |

Four cells are already occupied. The buffered provider needs a fifth cell to save its argument. Both providers guarantee a response with one free cell per call. At nine cells both providers can start, yet only the direct provider can both start and allocate the five-slot replacement. The direct result is `[41, 52, 52, 52, 52]` with empty scratch. The buffered result is `[41, 52]` with scratch `[9]`.

Both versions of the two-array wrapper infer a grant of `capacity + 26`, peak extra cells of `2*capacity + 7` and two frames. The inferred sufficient free space for the wrapper is `2*capacity + 8`. This is conservative. The provider's one-cell promise covers one call, while the wrapper may call it twice. A concrete run below the inferred allowance can still be admitted by preflight.

Run `python3 -B tests/provider_example.py` to replay all nine sizes with each provider and check data, work and cleanup. The same test covers a [second policy](../examples/library/sample-log.v) that performs the retry itself. This exercise tests documentation and library composition. Its close resemblance to the walkthrough limits what it tells us about new algorithms or human usability.
