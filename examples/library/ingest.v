pool steps 128 cells 9 slots 0 frames 3 {
  use "ingest.vlib";

  // Keep the pending packet ID until the log accepts its sample.
  own fn submitReading(array, array, word sample) returns (array, array) {
    first { call contract tryReading(sample); }
    match first {
      ok { second { trim 1; match { ok {} short {} } } }
      full {}
    }
  }

  draw 128;
  array log;
  push log 11;
  push log 23;
  array pending;
  push pending 42;
  array decode;
  push decode 99;

  let (log, pending) = call submitReading(log, pending, 31);
  if len(pending) == 1 {
    drop decode;
    let (log, pending) = call submitReading(log, pending, 31);
  } else {
    drop decode;
  };
  call relayReading(log, 0);
  drop pending;
  drop log;
}
