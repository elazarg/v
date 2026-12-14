# Public library agreement v1

Import `use "gate.vlib";`. Its only public operation is

```v
contract fn stage(mut array dst, array src, word limit) returns word
  steps at_most 48*n + 32 frames 3 append capped limit on full steps at_most 5 = stageImpl;
```

The library provides the implementation. Clients must call only `stage` and must avoid defining names starting with `stage`. All inputs are unsigned 32-bit words. Let d be the initial length of dst, m the length of src, and a = min(m, max(0, limit-d)). dst and src are distinct. If d+a exceeds the old capacity, a replacement needs d+a free cells while the old block remains live. Otherwise the existing allocation suffices. If there is insufficient space the call refuses, leaving both owners unchanged and returning no word. On success append the first a words of src to dst in order. The new capacity is max(old capacity, d+a). Never change src.

Return the one-based position of the first zero in the entire resulting dst, or zero if it has no zero. The position is a word modulo 2^32. The data semantics are a written promise by the library author. The compiler checks resource bounds and the preallocation policy. The body grant uses n=d+m. Only the published refund is available to preflight. This contract does not promise equal actual work across implementations.
