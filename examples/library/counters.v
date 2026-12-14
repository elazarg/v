pool steps 160 cells 7 slots 0 frames 1 {
  use "counters.vlib";
  draw 160;

  array counts;
  push counts 4294967294;
  push counts 3;
  push counts 6;
  call increment(counts, 0, 5);
  call increment(counts, 1, 0);
  call increment(counts, 7, 5);
  call decay(counts, 3) then word active;
  drop active;
  drop counts;
}
