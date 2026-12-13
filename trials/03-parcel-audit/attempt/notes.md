# Parcel weight audit submission

`client.py` exports `render(inputs: dict) -> str`. It binds fixture literals and the list's length metadata in `audit.v.template`. The pool sequence implements `audit_weights` at the pool boundary. The default passes the fixture's `k` directly to the two public shortlist calls. The V scan computes `p = min(k, floor(n/2))` and includes only those pairs.

`derived_count.py` is a development comparison. It passes `p` as the pool's shortlist literal after calculating it in Python. This runs the same V source and matches the intended selector calls, but its host-side pair-limit calculation falls outside the frozen trial's binding rule. Use `render` in `client.py` for the strict run.

## First compiler diagnostic

`counterexample.v` preserves the first attempted nested multi-array call. The frozen executable's first diagnostic was:

```text
counterexample.v: in audit_attempt: a stream accepts input loops and emits followed by an optional return
```

Two follow-up probes also failed. The parser rejected `call smallest(low, weights, pop limit)` with `line 8: expected ')', found 'limit'`. Binding an ordinary word return with `let p = call audit_limit(...)` produced `unknown ownership function 'audit_limit'`. The documented pool syntax accepts scalar literals in an ordinary array call, while `then push` can only route a return to storage. I did not find a route from a V-computed word to the count argument at the pool boundary.

## Control and resource accounting

- The fixture initialization preallocates exactly `n` words in one cursor visit, disposes of its seed owners and builds the caller's two-word report. The fixture costs linear work and has up to one transient cell beyond the caller's `n + 4` live cells. The audit begins at `call audit_clear_empty_report`.
- The binder allows space for the two shortlist headers and one empty auxiliary handle and clips the fixture's free capacity at twice the maximum selector output. Clipping affects only capacity beyond the two results' maximum demand. At entry to the first selector the three scratch headers are already occupied, and the live first result remains charged at entry to the second. The audit neither uses success refunds from provider-specific work nor calls any private provider function.
- On a zero-pair input the fixed function clears both report words and the outer probe returns before attempting a reservation. No audit scratch array or shortlist call is created. Positive cases create two fresh empty shortlist destinations.
- The ordinary probe cursor plans two emits per visit over two aliases of the weights. With the original list, its demand exceeds usable pool space and its preallocation refuses before any visit or write. On an actual selector refusal, the fallback swaps the weights handle with a fresh empty handle. The next probe sees an empty reader, succeeds without allocation and skips the later stage. A final probe on the auxiliary handle restores the original weights binding after either refusal. No writes touch the input. The two selectors run sequentially, and on first refusal no second selector runs.
- The scan uses a stateful cursor predicate to alternate low and high ranks. Saturation detects overflow by comparing the wrapped sum with its prior value. The first scan calculates both values before the report fields change. A word return carries one scalar, so two further scans route each field through `then push report` into the report's already reserved two slots. The resulting commit cannot require allocation. The report remains untouched if a selector refuses.
- Audit work outside the selectors is constant plus at most three scans of both results. The report and probe use constant private words. The peak selector frame requirement is three. The two fresh destination headers and the empty auxiliary handle account for three fixed extra cells on a positive-pair path.
- If `k <= floor(n/2)`, the strict selector limits and allocator decisions match the specification. Otherwise the strict calls select up to `r = min(k,n)` words apiece. If both succeed, the V scan still computes the intended report using the first `p` pairs. Either call can refuse earlier than prescribed when `r > p`. Strict peak result storage is then at most `2*r`, which is still `O(p+1)` because `r <= 2*p+1` for `p > 0`, but can exceed the explicit `2*p` cell limit. The development comparison has at most `2*p` result data cells.

## Trace and tests

The final `read report 0 -> ...` and `read report 1 -> ...` events carry the report words. The public status is `refused` if either `call smallest(...)` or `call largest(...)` reports `-> full`, and `ok` otherwise. A probe reporting `-> full` is expected control flow and does not indicate audit refusal. There are no selector call events for zero pairs. On the first failed shortlist, the trace has an explicit `smallest -> full` and no `largest`. The final account includes fixture initialization and destruction as well as the audit.

`python3 -B verify.py` compares the report, status and shortlist call order against an independent Python reference. It checks the audit phase's cell peak and its linear non-shortlist work bound from each trace. It exercises 86 fixtures on the supplied provider, including both visible cases, all three allocation outcomes, zero pairs, empty and singleton weights, duplicates, strict tolerance, overflow and generated small inputs. The strict run matched the prescribed status, report and selector decisions on 68 of 86. The host-derived count matched all 86. I also checked `visible.v` and the two-element counterexample in `failing_fixture.json`. The latter needs two result cells under the specification and four with the strict literal count. The strict trace has `smallest -> ok`, `largest -> full` and report `[9, 8]`, versus prescribed `ok` and `[1, 1]`.

The public facts consulted were `spec.md`, `API.md`, `Resources.md` sections on indexed and cursor loops, stream guards, capped contracts and word results, and `README.md` sections on pool and function syntax. I also read `plan.md` and used the frozen executable's diagnostics and traces. I used no provider declarations or implementation details and did not run the second provider.
