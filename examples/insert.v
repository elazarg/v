use "../lib/insert.vlib";

// Deliver the sorted array followed by a flag for the caller. A refusal
// leaves both original words in place and reports zero.
pool steps 54 cells 7 frames 2 delivers ([1,4,6], [1]) {
  array scores;
  push scores 1;
  push scores 6;
  call insort_right(scores, 4);
  array inserted;
  match scores {
    left  { push inserted 1; }
    right { push inserted 0; }
  }
  drop scores;
  drop inserted;
}
