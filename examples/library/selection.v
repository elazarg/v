pool steps 375 cells 10 slots 0 frames 3 {
  use "selection.vlib";
  draw 375;
  array samples;
  push samples 8;
  push samples 2;
  push samples 8;
  push samples 4;
  array best;
  call nlargest(best, samples, 0);
  call nlargest(best, samples, 2);
  array first;
  call take_first(first, best, 1);
  drop first;
  drop best;
  array cheapest;
  call nsmallest(cheapest, samples, 2);
  drop cheapest;
  drop samples;
}
