pool steps 5042 cells 17 slots 0 frames 1 {
  use "matrix.vlib";
  draw 5042;

  array left;
  push left 1;
  push left 2;
  push left 3;
  push left 4;
  array right;
  push right 5;
  push right 6;
  push right 7;
  push right 8;
  array dst;
  push dst 0;
  push dst 0;
  push dst 0;
  push dst 0;

  call multiplySquare(dst, left, right, 2);
  drop dst;
  drop right;
  drop left;
}
