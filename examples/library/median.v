pool steps 3000 cells 15 slots 0 frames 4 {
  use "median.vlib";

  // A lossy stream accepts the next sample after a refusal. The caller
  // can supply the same word after freeing space for a retry.
  own fn sample(Feed, word x) returns Feed {
    match {
      Ready { call contract offerMedian(x); }
      Full { call contract offerMedian(x); }
      Occupied { call contract openMedian(); }
    }
  }

  // Keep the report unchanged on empty input or insufficient report space.
  own fn finish(Median, array) returns ((array, array), array) {
    call contract readMedian();
    match { Written {} Empty {} Short {} }
    first { call contract closeMedian(); }
  }

  own fn summarize(Feed, array) returns ((array, array), array) {
    match first {
      Ready { call finish(); }
      Full { call finish(); }
      Occupied {}
    }
  }

  draw 3000;
  array low;
  array high;
  array report;
  push report 0;
  push report 0;
  // The staging buffer holds two cells. The sixth insertion needs both
  // old and new heap blocks live at once, so it will have to wait.
  array staging;
  push staging 0;
  let feed = call openMedian(low, high);
  let feed = call sample(feed, 8);
  let feed = call sample(feed, 2);
  let feed = call sample(feed, 17);
  let feed = call sample(feed, 5);
  let feed = call sample(feed, 11);
  let feed = call sample(feed, 7);
  drop staging;
  let feed = call retryMedian(feed, 7);
  let ((low, high), report) = call summarize(feed, report);
  drop report;
  drop low;
  drop high;
}
