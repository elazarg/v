pool steps 128 cells 14 slots 0 frames 2 {
  use "backfill.vlib";

  draw 128;
  array reference;
  push reference 8;
  push reference 19;
  array samples;
  push samples 0;
  push samples 7;
  push samples 0;
  push samples 0;
  let (reference, samples) = call backfill(reference, samples, 23);
  drop samples;
  drop reference;
}
