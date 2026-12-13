pool steps 10000000 cells 8192 slots 0 frames 2 {
  use "selection.vlib";
  draw 10000000;
  array values;
  push values 8;
  push values 2;
  push values 4;
  push values 2;
  array out;
  call nsmallest(out, values, 3);
  drop out;
  drop values;
}
