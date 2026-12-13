pool steps 3408 cells 8 slots 0 frames 3 {
  use "shortlist.vlib";

  draw 1712;
  array samples;
  push samples 8;
  push samples 2;
  push samples 8;
  push samples 4;
  array cheapest;
  array ballast;
  push ballast 9;

  // Releasing ballast leaves two cells and exactly the guaranteed retry credit.
  call smallest(cheapest, samples, 2) else {
    drop ballast;
    call smallest(cheapest, samples, 2);
  };

  // Fund the second selection without relying on the first success refund.
  draw 1696;
  drop cheapest;
  array best;
  call largest(best, samples, 2);
  drop best;
  drop samples;
}
