pool steps 144 cells 7 slots 0 frames 1 {
  use "attempt-1.vlib";
  draw 144;
  array pending;
  push pending 6;
  push pending 1;
  push pending 5;
  push pending 2;
  call serve(pending, 6, 3);
  call serve(pending, 9, 2);
  drop pending;
}
