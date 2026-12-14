pool steps 1300 cells 7 slots 0 frames 1 {
  use "peak.vlib";

  draw 1300;
  array samples;
  push samples 3;
  push samples 7;
  push samples 17;
  push samples 2;

  // Search a rising prefix, the full ridge, then an absent endpoint.
  call findPeak(samples, 1);
  call findPeak(samples, 3);
  call findPeak(samples, 4);
  drop samples;
}
