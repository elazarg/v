# Trial 07 public interface

Use `use "space.vlib";`. The only exported operation is

```v
exits CaptureSpace { Ready(array, array); Full(array, array); }

own fn prepareCapture(array, array, word width) returns CaptureSpace
prove {
  grant <= capacity + width + 14, extra_cells <= 2*capacity + width, frames <= 2;
  on Ready spare first >= width;
}
```

Send two independently owned arrays A, B and an unsigned 32-bit word. Both exits return **B, A**, contents intact. A keeps its allocation. The call attempts to make room for at least width further words on B. No other owners are affected and no obligation or held credit escapes. On Ready, an immediate reservation of width or less on B takes no new cells. On Full neither allocation changes. Width zero always fits.

Both providers follow this specified allocation policy. For length n and capacity c, if n + width <= c the call succeeds in place. Otherwise it requests exactly max(2c, n + width) free pool cells while the old buffer remains live. If they fit, B acquires that capacity and the previous c slots become free. Otherwise it returns Full. All size arithmetic is natural. This policy and preservation of data are behavioral promises. The prove clauses are checked. Capacity in a bound sums input capacities. No exact charge, hidden representation or other operation is promised.

The harness creates arrays left to right by pushes from zero capacity. A header costs one cell. On a full array a push uses max(1,2c) new slots before releasing c. Fixtures must afford initialization. The pool can call a named owning function with owned arrays and literal word arguments and observe the returned arrays, capacities and ledger. The harness can call another function on those outputs before dropping everything. Return arrays in a fixed order at the pool boundary. Public named exits are available inside V. Avoid host decisions or host arithmetic implementing the application.
