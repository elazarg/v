pool steps 17 cells 2 slots 0 frames 2 {
  use "stamp.vlib";

  draw 16;
  array a;
  push a 0;
  let a = call stamp(a, 4294967294);
  draw 1;
  drop a;
}
