pool steps 100000 cells 10 slots 0 frames 8 {
  use "client.vlib";
  draw 100000;
  array primary;
  push primary 77;
  push primary 80;
  array overflow;
  push overflow 88;
  push overflow 90;
  let (primary, overflow) = call stageBatch(primary, overflow, 31, 4, 4);
  drop primary;
  drop overflow;
}
