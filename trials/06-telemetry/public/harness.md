# Trial 06 harness

Submit a single V library `attempt/session.vlib` plus `attempt/NOTES.md`. The library owns one array and implements this interface. The library chooses the private representation of the nominal linear type `Session`.

```v
own fn openSession(array) returns Session
own fn tick(Session, word arg) returns Session
own fn closeSession(Session) returns array
```

The evaluator creates a pool, pushes the input words in order and transfers the array to `openSession`. It calls `tick` once for each command word, calls `closeSession` exactly once, then drops the result array `data`. There is no opportunity to inspect future commands, precompute a run in the loader or carry private state in the pool. The same library must work for all inputs. A client can stop after any prefix. The evaluator checks the returned array, held credits, cells, frames and grants. You can run `kit/v check attempt/session.vlib` or `kit/v trace attempt/test.v` with a pool containing `use "session.vlib";`. Keep scratch tests out of the final submission.

The primary question is whether the author can define the traversal and cleanup using general ownership, array and reservation operations. The primary implementation excludes built-in `walk`, `start` and `advance` and any wrappers using them. No extensions to V or host computations are allowed. All other existing language constructs are permitted. Optionally use `use "tickets.vlib";`, which exports opaque Ticket and public Attempt with Ready(Ticket) and Refused(array). `begin(array, word count)` returns Attempt. `commit(Ticket, word value)` appends count copies and returns array. `abort(Ticket)` preserves the initialized data and acquired allocation and returns array. No other imports allowed.

If the primary attempt cannot meet all requirements, seal the best primary submission and explain the obstruction. An optional, separately scored comparison in `attempt/with-walk/session.vlib` may use the built-in walk. Keep a record of the first diagnostic, any workaround, the invariant, cleanup rules, time/space argument and documents used. A complete pass requires all resource and behavioral requirements. Report partial results honestly.
