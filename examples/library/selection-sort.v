pool steps 700 cells 13 slots 0 frames 1 {
  use "selection-sort.vlib";
  draw 700;

  array readings;
  push readings 8;
  push readings 4294967295;
  push readings 2;
  push readings 8;
  push readings 0;
  call selectionSort(readings);
  drop readings;
}
