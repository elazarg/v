# Trial 05 protocol

We wanted a second draw after the latency task passed on the first submission. The [freeze](before.json) uses the same binary, language sources, interface and providers as trial 04. Documentation, the earlier trial archive and replay tooling changed between snapshots. The baseline SHA-256 digest is `0c38134a17692ca4f92f55355e529a22fd2ec4913172bb5b54feafae96d7b64a`.

## Draw

A fresh Sol 6.2 session was given the [shortlist API](public/API.md), [harness](public/harness.md) and unsigned word width. The instructions asked for four small, practical, multi-stage applications and excluded variations on earlier tasks. The author had no permission to inspect V, the example corpus or other trials. This is a draw within a deliberately chosen class of clients. It gives no population estimate of difficulty.

The [selection algorithm](draw.py) and [scorer](score.py) were fixed before proposal generation. The author wrote one line per proposal, then ran the draw once. The algorithm hashes the baseline digest followed by the exact proposal bytes and uses the low two bits of the first byte to pick one of the four lines in order. The author was instructed to keep that result, specify the client, budgets and examples, and seal the independent reference and hidden cases before revealing the choice. The [draw record](draw.txt) can be reproduced with `python3 -B draw.py`. The selection is deterministic given the two files.

## Implementation and scoring

A different fresh Sol 6.2 session gets ten minutes from disclosure to write one submission. Its allowed sources are the public documents and the frozen README, Resources, Ownership and ResourceFlow guides. The supplied wrapper supports check and trace, staging the heap provider privately. The two agents share a filesystem. Isolation depends on following the access instructions. The evaluator gives no programming hints.

The evaluator hashes the submission before opening the hidden cases. Each case is rendered once. The same pool is checked and traced with each provider. Only the provider import changes in the interface. The scorer is identical to trial 04. It checks the dropped output handles, the declared resource ceilings and cleanup. A failed check counts as an unadmitted case even if the submitted header lies within the ceiling. The evaluator separately reviews public API use, host code, generality, call counts and diagnostic history. The baseline and manifests are verified again before archiving.

A full pass requires all public requirements and every hidden case with both providers. We report failures and the first submission even if a separate investigation can explain or resolve them. Additional probes are outside the held-out denominator.
