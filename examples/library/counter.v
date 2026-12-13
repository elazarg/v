// A saved counter started near rollover. Encode a batch from the last checkpoint.
pool steps 104 cells 13 slots 0 frames 1 {
  use "codec.vlib";

  draw 104;
  array samples;
  push samples 4294967292;
  push samples 1;
  push samples 0;
  push samples 4294967295;
  push samples 8;

  call encode(samples, 4294967290);
  read samples 1;
  call decode(samples, 4294967290);
  read samples 1;
  drop samples;
}
