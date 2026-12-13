pool steps 100000 cells 12 slots 0 frames 8 {
  use "client.vlib";
  draw 100000;
  array primary;
  array overflow;
  let (primary, overflow) = call stageBatch(primary, overflow, 40, 10, 3);
  drop primary;
  drop overflow;
}
