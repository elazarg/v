pool steps 2060 cells 18 slots 0 frames 3 {
  use "heap.vlib";

  draw 2060;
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
  call nlargest(best, samples, 0);
  call nlargest(best, samples, 4);
  array first;
  call take_first(first, best, 2);
  drop first;
  drop best;

  array cheapest;
  call nsmallest(cheapest, samples, 4);
  drop cheapest;

  queue sums;
  // The path through indices 7, 3, 1, and 0 has sum 22.
  call leaf_path_sum(samples) then push sums;
  pop sums;
  drop sums;
  drop samples;
}
