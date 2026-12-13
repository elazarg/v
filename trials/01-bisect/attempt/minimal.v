pool steps 100 cells 3 slots 0 frames 2 {
  use "batch.vlib";
  draw 100;
  array sorted;
  array incoming;
  call insert_batch(sorted, incoming);
  drop incoming;
  drop sorted;
}
