pool steps 10000000 cells 8192 slots 0 frames 2 {
  use "selection.vlib";
  draw 10000000;
  array readings;
  push readings 0;
  push readings 2147483648;
  push readings 4294967295;
  push readings 1;
  array out;
  call nlargest(out, readings, 2);
  drop out;
  drop readings;
}
