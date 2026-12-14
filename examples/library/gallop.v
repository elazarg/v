pool steps 500 cells 13 slots 0 frames 1 {
  use "gallop.vlib";
  draw 500;
  array a;
  push a 2;
  push a 3;
  push a 5;
  push a 8;
  push a 8;
  push a 13;
  call gallop(a, 2);
  call gallop(a, 8);
  call gallop(a, 10);
  call gallop(a, 21);
  drop a;
}
