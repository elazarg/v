# Research directions

The main design question is which information a caller needs to compose proofs without seeing the callee. The [core language study](CoreLanguage.md) applies this question to ordinary array blocks, owning calls and portable pool clients. It covers the implemented stream compiler, reference rules for owner and pool operations and [amortized bounds for linked and modular reservations](CoreLanguage.md#a-bound-that-survives-a-chain-of-calls).

The [register experiment](RegisterMachine.md) checks work and call frames. [Resource pools](Resources.md) add owned queues, job slots, private grants and explicit sources and sinks. General references and suspension remain proposals.

## Prior work and decisions

| Question | Evidence | Decision for V |
| --- | --- | --- |
| Can work be owned and stored with data? | Charguéraud and Pottier [verified union-find in CFML](https://gallium.inria.fr/~fpottier/dev/uf/), combining a representation predicate with time credits and proving an amortized bound. | Allow an object invariant to own potential. Keep the actual work of one call distinct from the external credits charged to its caller. |
| Can programmers avoid spelling out every cost? | Hoffmann, Aehlig and Hofmann's [Resource Aware ML](https://www.cs.cmu.edu/~janh/assets/pdf/HoffmannAH12a.pdf) describes inference for multivariate polynomial resource bounds via amortized analysis. | Start with exact structural composition. Introduce unknown potential coefficients and check solver certificates when recursive data arrives. |
| Can accounting affect a program's answers? | Niu, Sterling, Grodin and Harper's [calf](https://arxiv.org/abs/2107.04663) separates observable behavior from reasoning about cost. | Keep ghost credits out of ordinary branching. A program that observes exhaustion would need a different specification. |
| Can a compiler return source-level costs? | [CerCo](https://homepages.inf.ed.ac.uk/bcampbe2/cerco/fopara13-author-final.pdf) investigates propagating object-code costs to source annotations through compilation. | Preserve provenance from each lowered block back to a source construct. Require a simulation and a cost certificate per lowering choice. |
| Where should suspended work keep its credits? | Das, Hoffmann and Pfenning's [resource-aware session types](https://www.cs.cmu.edu/~janh/assets/pdf/DasHP17.pdf) let processes and messages carry potential. [A Separation Logic for Effect Handlers](https://devilhena-paulo.github.io/files/separation-logic-effect-handlers.pdf) treats continuations in specifications of control effects. | Treat suspension as returning an owned continuation with a protocol and retained resources. Check each transition independently. |

## What the parallel experiments established

**Dependent budgets.** Knoth, Wang, Polikarpova and Hoffmann use conditional potential annotations to express bounds that depend on program values in [Resource-Guided Program Synthesis](https://tjknoth.github.io/raw/resyn.pdf). V uses a small decidable partition to test two related ideas. A precondition can price the entering register, and a postcondition can price the returned register. The most useful connection is at sequencing, where both contracts describe the same intermediate value. In [balance](../examples/receipt.v), this recovers an exact six-step proof from a call with an upper-bound entry contract.

**Reusable capacity.** Hoffmann’s [lecture notes on resource analysis](https://www.cs.uoregon.edu/research/summerschool/summer19/lecture_notes/hoffmann1.pdf) track peak usage and the resources left after evaluation. V's call frames are a special case with complete restoration. Thus the peak for sequencing is the maximum of the two peaks. The verified interpreter reserves a slot on entry to each call and restores it on return. Heap allocation and coroutines can retain storage across a boundary, so this simple composition law would misprice them.

**Shared compilation.** An output-sensitive price is specific to an implementation. The source and target agree on the result, but inlining changes both the receipt and the peak stack demand. The [pricing pass](../V/Sharing.lean) derives target summaries once in declaration order, using the same combinators as the source checker. The direct and inlined implementations of `balance` verify at (6 steps, 1 frame) and (5 steps, 0 frames). Caching the summaries avoids exponential analysis of repeated calls. It makes no claim about the cost of executing those calls.

## A signature for review

A useful public signature answers four questions. What may the function access? What must already be true? What changes on each exit? What work and temporary capacity must be supplied? Start with a small grammar, explicit units, canonical arithmetic, and one unambiguous place to look for each answer.

This sketch is prospective. See the [programming guide](Guide.md#language) for the implemented syntax.

```text
fn find(xs: read Slice<T, n>, key: T) -> Option<Index<n>>
  requires equality_is_pure<T>
  ensures result == first_match(xs, key)
  uses comparisons exact match result {
    Some(i) => i + 1,
    None    => n,
  }
  uses heap_bytes peak 0
```

The count assumes a left-to-right search that stops on the first match. It counts invocations of equality. Its machine work also depends on the equality implementation, address calculations, loads and control flow. A caller needs the pre-call bound `n` and a rule to reclaim `n - (i+1)` comparisons on early return. Quantify over the comparison implementation and its contract, so its resources compose at the call site.

For human review and generated code, allow inference on private definitions and print the proposed public contract in parseable form. Review signature changes as part of a diff. A budget supplied by the programmer stays fixed until explicitly edited. A diagnostic should identify the source operation, the inferred amount, the promised amount, and either a witness of failure or an unsolved implication. The current CLI already prints reusable polynomial expressions. Source spans and per-instruction explanations remain future work.

## Objects should own obligations too

[Mitchell and Plotkin](https://www.cs.cmu.edu/afs/cs/user/crary/www/819-f09/MitchellPlotkin88.pdf#page=5) treat an abstract data type as a representation packaged with its operations. For V, the issuer and consumer of a ticket have to agree on the private type within a library. [Opaque comparison](Modularity.md#choosing-a-boundary-when-a-representation-changes) allows the other library to make a different choice. Both must establish the same named promises.

[Charguéraud and Pottier](https://www.chargueraud.org/research/2017/credits_jar/credits_jar.pdf#page=26) account for potential in a data structure's representation predicate. V's [ticket experiment](../experimental/modularity/README.md) shows why a reusable cost proof must distinguish potential from liquid funds. The providers agree on a lower bound on width. Yet they can return different amounts of spendable credit at acquisition. A future contract for a whole client that holds tickets between calls must also budget intermediate funding and final cleanup.

Separate an object's physical representation from a logical description of its private state. Candidates for the latter include owned regions, permissions, a protocol state, prepaid work and the cost of destruction. Ordinary immutable facts can be copied. Exclusive ownership, prepaid credits and the obligation to close a handle move with the object. A borrow cannot spend its owner's private balance unless the method contract transfers that right.

For an operation with no other sources or sinks of work, demand the conservation equation

```text
caller payment + potential before = actual work + potential after + refund
```

The [implemented two-stack queue](../V/Queue.lean) is the first example. Count one unit per stack push or pop, with other operations outside this particular metric. Each enqueue pays three units. One pushes the element, and two stay attached to it in the input stack. When the output stack is empty, moving k elements performs 2k operations using those deposits. A successful dequeue spends one new unit on its final pop. The invariant is twice the number of elements still in the input stack. Dropping a nonempty queue pays the cleanup cost for all live cells and returns residual potential to the free balance.

Peak memory follows a different rule. For sequential blocks with peak additional live bytes `p₁` and `p₂`, let `d₁` be the first block's net change in live bytes. The combined peak above entry is `max(p₁, d₁ + p₂)` when the measures include the entry state and share a consistent baseline. A function returning an allocation changes the baseline for its caller. A scalar maximum alone loses this information.

## Coroutines should return ownership at every yield

Model one resumption as a finite transaction. The handle contains the saved continuation, its frame, retained permissions, potential, and any pending cleanup obligation. Consuming the old handle prevents resuming the same state twice.

```text
resume(Handle<S>, input, budget)
  -> Yield(value, Handle<S'>, refund)
   | Done(result, released, refund)
   | Failed(error, released, refund)

cancel(Handle<S>, cleanup_budget)
  -> (released, refund)
```

On yield, partition each owned resource among what was consumed, what the receiver gets, and what the new handle keeps. Validate this partition on every exit. An exclusive borrow held across suspension must remain unavailable to the caller until it is released. Cancellation must have a budget, either deposited at creation or obtained through an explicit precondition. A useful first test is a generator holding a single buffer, cancelled after each possible yield. Prove that cancellation releases the buffer exactly once and cannot strand unpaid cleanup.

Per-resumption termination does not imply eventual completion. Blocking and scheduling require separate progress assumptions, while work credits bound the executing steps. A finite protocol can additionally carry a decreasing rank for an end-to-end completion proof.

## Further experiments

The [roadmap](Roadmap.md) sets the active priorities and acceptance tests. These experiments remain available as follow-ups.

1. **Richer postconditions.** Split the positive class at one, then measure how many previously unknown decrements become exact. Expose the inferred register facts in a stable public interface and check substitution across versions. The [receipt example](../examples/receipt.v) already covers unequal path totals with an upper bound.
2. **Target events.** Implement the event-vector experiment in [the register machine notes](RegisterMachine.md). Change an instruction price and demonstrate that a pinned budget can fail while the returned value is preserved. Keep the sharing regression in [the register tests](../TestSuite/Registers.lean).
3. **Owned state.** The [stock trial](../trials/09-stock/REPORT.md) exercised two independent owners on four exits. A supplier could still create stock while satisfying its resource contracts. Study which relations between inputs and outputs a client needs to exclude such a substitution.
4. **Suspension.** The [word walk](../examples/library/word-walk.vlib) and [segmented delta encoder](../examples/library/segmented-delta.vlib) use library-defined suspended owners. The next proof concerns the storage needed to save the state again after a resume.

The key proof obligation at each stage is that a caller can substitute another implementation satisfying the same public contract. The whole-program pricing experiment is allowed to see more information and must be rerun when linked bodies change.
