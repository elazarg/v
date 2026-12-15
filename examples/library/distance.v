pool steps 7636 cells 25 slots 0 frames 1 {
  use "distance.vlib";
  draw 7636;

  array text;
  push text 9;
  push text 1;
  push text 2;
  push text 4;
  push text 8;
  array row;
  push row 99;
  push row 99;
  push row 99;
  push row 99;
  push row 77;
  array pattern;
  push pattern 1;
  push pattern 2;
  push pattern 3;

  // Full edit distance and best matching substring, with one reused row.
  call editDistance(row, text, pattern, 0);
  call editDistance(row, text, pattern, 1);

  // A shared input can occupy both reader positions.
  call editDistance(row, pattern, pattern, 0);

  // Five initialized words in the row, even though its capacity is eight.
  call editDistance(row, pattern, text, 0);
  drop pattern;
  drop text;
  drop row;
}
