pool steps 169 cells 13 slots 0 frames 2 {
  use "indexed.vlib";

  draw 169;
  array capture;
  push capture 8;
  push capture 4294967295;
  push capture 4;
  push capture 0;
  push capture 9;
  call newestFirstDeltas(capture);
  read capture 1;
  call decodePairDeltas(capture);
  read capture 4;
  drop capture;
}
