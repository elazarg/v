use "lib/median-heaps.vlib";

// Keep the lower heap one element larger when the sample count is odd.
// A refusal returns the original pair, so the caller can retry the sample.
proc offer((array, array) heaps, word x)
    returns (((array, array) | (array, array)) feed) {
  unpack heaps as low high;
  word pivot = 0;
  if len(low) == len(high) {
    call rootOr(high, x) into pivot;
    issue low 1;
    match low {
      left {
        fill low min(x, pivot);
        call raiseLeaf(low, 1);
        if x > pivot { call replaceRoot(high, x, 0); }
        pack low high as feed;
        left feed (array, array);
      }
      right {
        pack low high as feed;
        right feed (array, array);
      }
    }
  } else {
    call rootOr(low, x) into pivot;
    issue high 1;
    match high {
      left {
        fill high max(x, pivot);
        call raiseLeaf(high, 0);
        if x < pivot { call replaceRoot(low, x, 1); }
        pack low high as feed;
        left feed (array, array);
      }
      right {
        pack low high as feed;
        right feed (array, array);
      }
    }
  }
  drop pivot;
}

// A new sample supersedes any refused sample.
proc sample(((array, array) | (array, array)) feed, word x) {
  match feed { left {} right {} }
  call offer(feed, x) as (feed);
}

// Retry only the failed insertion. A successful sample must never be duplicated.
proc retry(((array, array) | (array, array)) feed, word x) {
  match feed {
    left { left feed (array, array); }
    right { call offer(feed, x) as (feed); }
  }
}

proc summarize(((array, array) | (array, array)) feed, array report)
    returns (array low, array high, array report) {
  match feed { left {} right {} }
  unpack feed as low high;
  call writeMedian(report, low, high);
}

pool {
  array low;
  array high;
  pack low high as feed;
  left feed (array, array);
  array report;
  push report 0;
  push report 0;
  array staging;
  push staging 0;
  call sample(feed, 8);
  call sample(feed, 2);
  call sample(feed, 17);
  call sample(feed, 5);
  call sample(feed, 11);
  // At sixteen cells the sixth insertion fails with staging still live.
  // At eighteen it succeeds immediately. Both paths publish [7,8].
  call sample(feed, 7);
  drop staging;
  call retry(feed, 7);
  call summarize(feed, report);
  drop report; // [7,8] after six successful insertions
  drop low;
  drop high;
}
