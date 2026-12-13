pool steps 2000 cells 16 slots 0 frames 2 {
  use "interval.vlib";
  draw 2000;
  array sorted;
  call bisect_right(sorted, 0);
  push sorted 0;
  push sorted 2;
  push sorted 2;
  push sorted 4294967295;
  call bisect_left(sorted, 2);
  call bisect_right(sorted, 2);
  call closed_interval_count(sorted, 1, 2);
  call insort_right(sorted, 2);
  drop sorted;
}
