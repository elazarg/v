// A diagnostic control with three literal calls. This is not insert_batch.
pool steps 2000 cells 20 slots 0 frames 1 {
  use "bisect.vlib";
  draw 2000;
  array sorted;
  push sorted 1;
  push sorted 3;
  call insort_right(sorted, 3);
  call insort_right(sorted, 0);
  call insort_right(sorted, 1);
  drop sorted;
}
