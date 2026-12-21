# What would make V useful?

Can an unfamiliar author predict a budget from public contracts, then
keep the same client when a provider changes? A reviewer should be able
to check the calculation by hand and reproduce a failure. We study AI
authors. The [observatory pilot](../trials/01-observatory/REPORT.md) and
[label press pilot](../trials/02-handoff/REPORT.md) each cover one
first attempt. The second includes cancellation, refusal and a
[hand calculation](Portable.md) from the generated public interface.

Start with the [sample log](Log.md). Check the cost of admission, then
ask whether **every** sufficiently large pool delivers the requested
records. A provider that always refuses can meet an upper bound. Exact
delivery needs its own check after linking.

## Five commitments for 0.1

1. **One language.** Use the [same rules](Prices.md) to price words,
   arrays, loans and linear owners. Include the cost of failure, cleanup
   and the [next call on a suspended owner](Resumption.md).
2. **Replace providers.** Fix the interface first. Check both providers
   against it, reject weakened promises, and distinguish [portable
   admission](Modules.md#portable-admission) from the data each delivers.
3. **Explain failures.** Identify a failing promise, budget or storage
   interval and give a reproducible case. Distinguish a charged refusal,
   insufficient funding and an inconclusive checker run.
4. **Test the public workflow.** Freeze the tools and guides. Separate
   design, authorship and scoring. Keep the first prediction and program,
   then check data, charges and cleanup with a faulty provider as a control.
5. **Keep evidence replayable.** Pin the toolchain, test against
   independent models and [audit the proof dependencies](Verification.md).
   State exactly what is trusted between source text and checked terms.

The current target is checked library code. A V step carries no claim
about elapsed time on a machine. The `pre-greenfield` snapshot preserves
the original trials, pipes, terminals, task slots and hardware studies.
See the [migration notes](../README.md#earlier-programs) for the comparison.

## From a public bill to an executable

[Comparing V with Anthropic’s Rattle](Rattle.md) separates the space
needed for a result from the resources needed to run the program. It
proposes a compilation experiment using V’s ingest client.
