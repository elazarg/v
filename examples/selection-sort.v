use "../lib/selection-sort.vlib";

pool {
  array readings;
  push readings 8;
  push readings 4294967295;
  push readings 2;
  push readings 8;
  push readings 0;
  call selectionSort(readings);
  // [0, 2, 8, 8, 4294967295]
  drop readings;
}
