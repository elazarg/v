use "../lib/heap.vlib";

pool {
  array samples;
  push samples 8;
  push samples 2;
  push samples 8;
  push samples 4;
  push samples 12;
  push samples 3;
  push samples 1;
  push samples 8;

  array best;
  push best 0;
  push best 0;
  push best 0;
  push best 0;
  call largest(best, samples);
  drop best; // [12, 8, 8, 8]

  array cheapest;
  push cheapest 4294967295;
  push cheapest 4294967295;
  push cheapest 4294967295;
  push cheapest 4294967295;
  call smallest(cheapest, samples);
  drop cheapest; // [1, 2, 3, 4]

  word total = 0;
  call leaf_path_sum(samples) into total;
  array sums;
  push sums total;
  drop total;
  drop sums; // [22] from positions 7, 3, 1 and 0
  drop samples;
}
