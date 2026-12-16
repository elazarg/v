// A zero reading is a heartbeat. Acknowledge it without adding a sample.
proc tryReading(array log, word sample) returns ((array | array) log) {
  if sample == 0 {
    left log array;
  } else {
    issue log 1;
    match log {
      left { fill log sample; left log array; }
      right { right log array; }
    }
  }
}

// The packet ID remains pending on a refusal.
proc submitReading(array log, array pending, word sample) {
  call tryReading(log, sample);
  match log {
    left { trim pending; }
    right {}
  }
}

pool steps 56 cells 9 frames 2 delivers ([99], [], [11,23,31]) {
  array log;
  push log 11;
  push log 23;
  array pending;
  push pending 42;
  array decode;
  push decode 99;

  call submitReading(log, pending, 31);
  drop decode;
  if len(pending) == 1 {
    call submitReading(log, pending, 31);
  }

  call tryReading(log, 0);
  match log { left {} right {} }
  drop pending;
  drop log;
}
