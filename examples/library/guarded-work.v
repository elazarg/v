// Two ways to copy timers after one tick, then mark which ones still run.
// With 5, 6 and 7 cells, neither copy fits, only the batch fits, then both fit.
pool steps 95 cells 7 slots 0 frames 2 {
  fn remaining(word t) returns word steps infer {
    if t == 0 { return 0; }
    return t - 1;
  }

  fn streamTimers(mut array dst, array timers) steps infer {
    for t in timers { emit dst remaining(t); }
  }

  fn appendTimer(mut array dst, word t) steps infer {
    try reserve dst else return;
    push dst t;
  }

  fn batchTimers(mut array dst, array timers) steps infer {
    for t in timers { call appendTimer(dst, remaining(t)); }
  }

  fn markRunning(mut array timers) steps infer {
    for t in timers {
      if remaining(t) { set t = 1; } else { set t = 0; }
    }
  }

  draw 95;
  array timers;
  push timers 0;
  push timers 4;

  array streamed;
  call streamTimers(streamed, timers) else {};
  drop streamed;

  array batched;
  call batchTimers(batched, timers) else {};
  drop batched;

  call markRunning(timers);
  drop timers;
}
