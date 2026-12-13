pool steps 200 cells 3 slots 0 frames 1 {
  use "bisect.vlib";
  draw 200;
  array sorted;
  push sorted 4294967295;
  call insort_right(sorted, 0) else { read sorted 0; };
  drop sorted;
}
