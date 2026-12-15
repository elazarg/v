pool steps 148 cells 7 slots 0 frames 1 {
  use "attempt-1.vlib";
  draw 148;
  array pending;
  push pending 6;
  push pending 1;
  push pending 5;
  push pending 2;
  call serve(pending, 6, 3) then word first;
  drop first;
  call serve(pending, 9, 2) then word second;
  drop second;
  drop pending;
}
