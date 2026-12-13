pool steps 10000000 cells 8192 slots 0 frames 2 {
  use "selection.vlib";
  draw 10000000;
  array first;
  push first 11;
  push first 2;
  array second;
  push second 9;
  push second 2;
  push second 5;
  array out;
  array low1;
  array low2;
  call nsmallest(low1, first, 3);
  call nsmallest(low2, second, 3);
  array merged;
  call take_first(merged, low1, 4294967295);
  call merge(merged, low2);
  call take_first(out, merged, 3);
  drop merged;
  drop low2;
  drop low1;
  drop out;
  drop second;
  drop first;
}
