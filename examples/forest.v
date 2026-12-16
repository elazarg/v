use "../lib/forest.vlib";

pool {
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

  // Form two components of size four, then unite them.
  call forest_union(forest, 0, 1);
  call forest_union(forest, 2, 3);
  call forest_union(forest, 4, 5);
  call forest_union(forest, 6, 7);
  call forest_union(forest, 0, 2);
  call forest_union(forest, 4, 6);
  word result = 0;
  array answers;
  call forest_connected(forest, 0, 4) into result;
  push answers result;
  call forest_union(forest, 0, 4) into result;
  push answers result;

  // Compress the path 7 -> 6 -> 4 -> 0 and check the new connection.
  call forest_find(forest, 7) into result;
  push answers result;
  call forest_connected(forest, 0, 7) into result;
  push answers result;

  // A redundant union and an invalid vertex leave this forest alone.
  call forest_union(forest, 7, 0) into result;
  push answers result;
  call forest_union(forest, 3, 8) into result;
  push answers result;
  call forest_find(forest, 4294967295) into result;
  push answers result;
  drop result;
  drop answers; // [0, 1, 0, 1, 0, 0, 4294967295]
  drop forest;  // [2147483655, 0, 0, 2, 0, 4, 0, 0]
}
