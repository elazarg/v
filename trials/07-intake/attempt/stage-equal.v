pool steps 100000 cells 7 slots 0 frames 8 {
  use "client.vlib";
  draw 100000;
  array primary;
  push primary 77;
  array overflow;
  push overflow 88;
  let (primary, overflow) = call stageBatch(primary, overflow, 0, 1, 0);
  drop primary;
  drop overflow;
}
