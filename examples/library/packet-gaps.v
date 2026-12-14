// Sequence numbers wrap. Treat jumps of half a cycle or more as stale.
pool steps 108 cells 4 slots 0 frames 1 {
  exits Gap { Ignored(array); Logged(array); Full(array); }

  own fn recordGap(array, word previous, word current) returns Gap
  prove {
    grant <= capacity + 24, extra_cells <= 2*capacity + 1, frames <= 1;
    progress with 0 free_cells;
    on Ignored grant <= 14, extra_cells <= 0;
    on Full net_debit <= 23, extra_cells <= 0, growth <= 0;
  } {
    word distance = current - previous;
    if distance <= 1 {
      wrap Gap.Ignored;
    } else {
      if distance >= 2147483648 {
        wrap Gap.Ignored;
      } else {
        word missing = min(255, distance - 1);
        reserve 1;
        match {
          ready { fill missing; wrap Gap.Logged; }
          refused { wrap Gap.Full; }
        }
      }
    }
  }

  own fn resume(Gap) returns array {
    match { Ignored {} Logged {} Full {} }
  }

  draw 108;
  array log;
  let result = call recordGap(log, 4294967294, 1);
  let log = call resume(result);
  let result = call recordGap(log, 1, 2);
  let log = call resume(result);
  let result = call recordGap(log, 2, 1);
  let log = call resume(result);
  let result = call recordGap(log, 2, 500);
  let log = call resume(result);
  let result = call recordGap(log, 500, 504);
  let log = call resume(result);
  drop log;
}
