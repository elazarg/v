pool steps 126 cells 9 slots 0 frames 2 {
  use "stereo-codec.vlib";
  draw 126;
  array left;
  push left 4294967294;
  push left 1;
  push left 8;
  array right;
  push right 9;
  push right 4;
  word leftBase = 4294967295;

  // Each channel uses its own previous sample to compute the first difference.
  let packet = call encodeStereo(left, right, word leftBase, 6);
  let (left, right) = call openStereo(packet);
  read left 0;
  read right 1;

  let (left, right) = call decodeStereo(left, right, word leftBase, 6);
  drop left;
  drop right;
  drop leftBase;
}
