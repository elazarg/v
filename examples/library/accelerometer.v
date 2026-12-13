// The wrapped sample increments rise by one each time after the first pair.
pool steps 194 cells 13 slots 0 frames 2 {
  use "codec.vlib";

  draw 194;
  array readings;
  push readings 4294967290;
  push readings 4294967294;
  push readings 3;
  push readings 9;
  push readings 16;

  call encodeTwice(readings);
  read readings 2;
  call decodeTwice(readings);
  read readings 2;
  drop readings;
}
