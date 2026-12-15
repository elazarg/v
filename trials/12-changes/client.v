pool steps 2000 cells 20 slots 0 frames 1 {
  use "provider.vlib";
  draw 2000;

  // Unequal lengths, with right's length limiting the writes.
  array output;
  push output 7;
  push output 8;
  push output 9;
  push output 10;
  array left;
  push left 2;
  push left 4;
  push left 9;
  array right;
  push right 2;
  push right 5;

  call markChanges(output, left, right);
  drop output;
  drop left;
  drop right;

  // Both positions match, so the count and written flags are zero.
  array output;
  push output 12;
  push output 13;
  array left;
  push left 6;
  push left 4294967295;
  array right;
  push right 6;
  push right 4294967295;

  call markChanges(output, left, right);
  drop output;
  drop left;
  drop right;
}
