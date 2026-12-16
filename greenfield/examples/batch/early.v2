use "records-first.vlib";

// Release any retained record capacity before asking for the fallback slots.
pool steps 25 cells 3 frames 2 delivers ([], [42,42]) {
  array records;
  array index;
  call book(records, index);
  match job {
    left  { call abandon(job) as (records, index); }
    right { unpack job as records index; }
  }
  drop records;
  reserve index 2 { fill index 42; } else {}
  drop index;
}
