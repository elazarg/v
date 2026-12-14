// Keep the full run of identical readings if it fits. A single reading is
// enough to record the value when a run must be compacted.
pool steps 29 cells 5 slots 0 frames 2 {
  use "sample-log.vlib";

  exits SampleBatch { Complete(array); Compact(array); Unrecorded(array); }

  own fn logBatch(array, word count, word sample) returns SampleBatch
  prove {
    grant <= capacity + count + 17, extra_cells <= 2*capacity + count + 3, frames <= 2;
    progress with 1 free_cells;
  } {
    call contract appendSamples(count, sample);
    match {
      Appended { wrap SampleBatch.Complete; }
      Full {
        reserve 1;
        match {
          ready { fill sample; wrap SampleBatch.Compact; }
          refused { wrap SampleBatch.Unrecorded; }
        }
      }
    }
  }

  own fn closeBatch(SampleBatch) returns array {
    match { Complete {} Compact {} Unrecorded {} }
  }

  draw 29;
  array log;
  push log 41;
  let batch = call logBatch(log, 10, 52);
  let log = call closeBatch(batch);
  drop log;
}
