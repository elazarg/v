// Parse 123456789012345678901234567890 in groups of nine decimal digits.
// The array stores the 97-bit result in little-endian base 2^32.
pool steps 28 cells 7 slots 0 frames 0 {
  draw 28;
  array a;
  push a 0;
  write a 0 123;
  muladd a 1000000000 456789012;
  muladd a 1000000000 345678901;
  muladd a 1000000000 234567890;

  // Read the low word, then take the finished words from high to low.
  move a words;
  read words 0;
  pop words;
  pop words;
  pop words;
  pop words;
  drop words;
}
