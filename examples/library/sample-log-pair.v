pool steps 200 cells 12 slots 0 frames 2 {
  use "sample-log-buffered.vlib";

  own fn submitSamples(array, array) returns (array, array) {
    first { call contract appendSamples(4, 52); }
    match first {
      Appended { second { trim 1; match { ok {} short {} } } }
      Full {
        first {
          call contract appendSamples(1, 52);
          match { Appended {} Full {} }
        }
      }
    }
  }

  draw 200;
  array log;
  push log 41;
  array scratch;
  push scratch 9;
  let (log, scratch) = call submitSamples(log, scratch);
  drop log;
  drop scratch;
}
