pool steps 5049 cells 21 slots 0 frames 3 {
  use "fuzzy.vlib";

  own fn retrySearch(Similarity) returns ((array, array), array) {
    match {
      Scored {}
      NoSpace {
        call contract compareWords(1, 4);
        match { Scored {} NoSpace {} TooLong {} NoReport {} }
      }
      TooLong {}
      NoReport {}
    }
  }

  draw 5049;
  array text;
  push text 9;
  push text 1;
  push text 2;
  push text 4;
  push text 8;
  array pattern;
  push pattern 1;
  push pattern 2;
  push pattern 3;
  array report;
  push report 99;
  array staging;
  push staging 0;

  // Four row words and a scratch header won't fit yet.
  let result = call compareWords(((text, pattern), report), 1, 4);
  drop staging;

  // Retry only on NoSpace. The closest substring is one edit away.
  let ((text, pattern), report) = call retrySearch(result);
  drop report;
  drop pattern;
  drop text;
}
