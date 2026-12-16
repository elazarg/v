use "../lib/distance.vlib";

pool {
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

  word d = 0;
  array answers;
  call editDistance(row, text, pattern, 0) into d;
  push answers d;
  call editDistance(row, text, pattern, 1) into d;
  push answers d;
  call editDistance(row, pattern, pattern, 0) into d;
  push answers d;
  // The row needs six words for this final call. Preserve the previous row.
  call editDistance(row, pattern, text, 0) into d;
  push answers d;

  drop d;
  drop answers; // [3, 1, 0, 4294967295]
  drop pattern;
  drop text;
  drop row;     // [3, 2, 1, 0, 77]
}
