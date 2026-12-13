pool steps 100000 cells 8 slots 0 frames 8 {
  use "client.vlib";
  draw 100000;
  array primary;
  array overflow;
  push overflow 4;
  push overflow 5;
  push overflow 6;
  let (primary, overflow) = call stageBatch(primary, overflow, 30, 8, 3);
  let (primary, overflow) = call finishBatch(primary, overflow, 7);
  drop primary;
  drop overflow;
}
