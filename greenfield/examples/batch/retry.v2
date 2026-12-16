use "offsets-first.vlib";

// A fallback writes only the index. Keep both buffers live until it finishes.
pool steps 25 cells 4 frames 2 delivers ([], [42,42]) {
  array records;
  array index;
  call book(records, index);
  match job {
    left  { call abandon(job) as (records, index); }
    right { unpack job as records index; }
  }
  reserve index 2 { fill index 42; } else {}
  drop records;
  drop index;
}
