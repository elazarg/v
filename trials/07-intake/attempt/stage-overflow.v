pool steps 100000 cells 7 slots 0 frames 8 {
  use "client.vlib";
  draw 100000;
  array primary;

  array overflow;

  let (primary, overflow) = call stageBatch(primary, overflow, 21, 8, 2);
  drop primary;
  drop overflow;
}
