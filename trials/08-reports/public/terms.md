# Reading interface, version 1

Use `use "reading.vlib";` and `call contract tryReading(sample);` inside an owning function. The public declaration is

```v
own fn tryReading(array, word sample) returns loan(array)
prove {
  grant <= capacity + 14, extra_cells <= 2*capacity + 1, frames <= 2;
  on full extra_cells <= 0, growth <= 0;
}
```

Both exits carry the exclusive array. Match with `match { ok { ... } full { ... } }`. Zero is a heartbeat that always returns ok and leaves the array unchanged. A nonzero 32-bit sample appends that word and returns ok if there is spare capacity. Otherwise the old block remains live while acquiring max(1, 2*capacity) additional cells. If available, use that as the new capacity, release the old block and append the word. If unavailable, return full with the original array exactly unchanged. Resource promises are checked. The functional and allocation behavior is supplied by the author. Each live array occupies one header cell plus its capacity. The pool provides finite space shared among all owners. A failed attempt still costs work. No timing or exact refund beyond the public contract is promised.
