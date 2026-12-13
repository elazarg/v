pool steps 1000 cells 8 slots 0 frames 3 {
  use "shortlist.vlib";
  draw 1000;
  array low;
  array weights;
  queue limit;
  push limit 1;
  call smallest(low, weights, pop limit);
  drop low;
  drop weights;
  drop limit;
}
