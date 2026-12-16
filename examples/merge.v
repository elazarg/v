use "../lib/merge.vlib";

pool {
  array out;
  array first;
  array second;
  push first 1;
  push first 4;
  push second 2;
  push second 4;
  push second 7;
  call mergeSorted(out, first, second) upto 6 {
  } else {
    push out 99;
  }
  drop out;
  drop first;
  drop second;
}
