pool steps 2000 cells 13 slots 0 frames 2 {
  use "forest.vlib";
  draw 2000;
  array forest;
  push forest 99;
  push forest 99;
  push forest 99;
  push forest 99;
  push forest 99;
  push forest 99;
  push forest 99;
  push forest 99;
  call forest_init(forest);
  call forest_union(forest, 0, 1);
  call forest_union(forest, 2, 3);
  call forest_union(forest, 4, 5);
  call forest_union(forest, 6, 7);
  call forest_union(forest, 0, 2);
  call forest_union(forest, 4, 6);
  call forest_connected(forest, 0, 4);
  call forest_union(forest, 0, 4);
  call forest_find(forest, 7);
  call forest_connected(forest, 0, 7);
  call forest_union(forest, 7, 0);
  call forest_union(forest, 3, 8);
  call forest_find(forest, 4294967295);
  drop forest;
}
