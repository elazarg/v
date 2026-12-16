use "records-first.vlib";

pool steps 30 cells 7 frames 2 delivers ([7,7,7], [42,42]) {
  array records;
  array index;
  call book(records, index);
  match job {
    left  { call publish(job, 7, 42) as (records, index); }
    right { unpack job as records index; }
  }
  drop records;
  drop index;
}
