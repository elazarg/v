pool steps 2000 cells 20 slots 0 frames 2 {
  use "batch.vlib";
  draw 2000;
  array sorted;
  push sorted 1;
  push sorted 3;
  array incoming;
  push incoming 3;
  push incoming 0;
  push incoming 1;
  call insert_batch(sorted, incoming);
  drop incoming;
  drop sorted;
}
