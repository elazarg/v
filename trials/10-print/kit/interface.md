# Submission and harness

Write `work/client.vlib` using V and `use "gate.vlib";`. The evaluator supplies gate.vlib. The declared order of Decision tags in spec.md is part of the interface. Replace Tag below with one declaration per required exit. Choose names for the word parameters, keeping the order specified by the task.

```v
exits Decision {
  Tag((array, array), array);
}
own fn process((array, array), array, word x, word y) returns Decision
prove {
  grant <= 300*capacity + 512, extra_cells <= 4*capacity + 4, frames <= 6;
  progress with 0 free_cells;
} {
  // Your implementation
}
```

Publish the proof clauses above. Local V helpers and declarations are allowed in the same file. Only call the supplied library via its public operation. The client must use the returned word to make its decisions. All behavior must be implemented in V. Each schedule starts with the specified contents, capacities and number of free pool cells. The harness consumes the exit after every call and returns the arrays to the next call in the same order. The harness has its own storage outside the stated free cells. It will observe the final arrays, capacities and exits, the receipts and cleanup. The limits in the declaration apply to process including its own dispatch.

Use the public wrapper `./v check work/client.vlib`. Optional self-authored pool programs may go in `work/` as .v files. Run them with `./v trace work/test.v`. The wrapper supplies the public library during each command and filters its private function summaries. This does not require a local copy of gate.vlib. No host workarounds. Record first errors, assumptions and remaining limitations in `work/notes.md`. Write only under work/. Do not inspect the wrapper, compiler, implementation sources, repository, hidden material or other directories.
