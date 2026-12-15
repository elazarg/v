# Enrollment provider

A roster is an array of 32-bit identifiers in arrival order. Its initial contents are arbitrary and may contain duplicates. A query must leave them intact. Work with zero additional free cells, returning a refusal if a new allocation cannot fit. Export only the following types and operations. Both implementations use the same private payload for the current replacement checker.

```v
export Slot, Offer, inquire, acceptSlot, releaseSlot;
linear Slot { Held(pending); measure width = reserved; }
exits Offer { Present(array); Open(Slot); Full(array); }

own fn inquire(array, word id) returns Offer
prove {
  progress with 0 free_cells;
  grant <= 16*capacity + 32, extra_cells <= 2*capacity + 1, frames <= 2;
  on Open measure width >= 1;
} { ... }

own fn acceptSlot(Slot, word id) returns array
prove {
  progress with 0 free_cells;
  grant <= 6, extra_cells <= 0, frames <= 1;
} { ... }

own fn releaseSlot(Slot) returns array
prove {
  progress with 0 free_cells;
  grant <= 6, extra_cells <= 0, frames <= 1;
  spare >= input.width;
} { ... }
```

If the identifier already occurs, return Present without attempting allocation. Otherwise try to reserve one position using ordinary array reservation. Return Open on success or Full on refusal. While the offer is open the owner holds the reservation. The caller can accept once, appending the supplied identifier, or release once, retaining any enlarged allocation and all original contents. Present and Full preserve the allocation. Do not make extra allocations.
