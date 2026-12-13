pool steps 10000000 cells 8192 slots 0 frames 2 {
  use "selection.vlib";
  draw 10000000;
  array left;
  push left 0;
  push left 3;
  push left 3;
  array right;
  push right 1;
  push right 3;
  push right 8;
  array out;
  call take_first(out, left, 4294967295);
  call merge(out, right);
  drop out;
  drop right;
  drop left;
}
