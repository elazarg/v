pool steps 108 cells 15 slots 0 frames 4 {
  use "portable-batches.vlib";
  draw 108;
  array a;
  push a 41;
  let a = call eightBatches(a, 2);
  drop a;
}
